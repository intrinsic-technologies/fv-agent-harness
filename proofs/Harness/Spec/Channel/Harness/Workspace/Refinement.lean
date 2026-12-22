import Harness.Spec.Channel.Harness.Workspace.Readers

set_option autoImplicit false
namespace JobChannel.Harness.Workspace
open Tools

def occurrence : Request → Option (Frame × Nat)
  | .start i f => some (f,i)
  | _ => none

private theorem block_starts (i : Nat) (f : Frame) (c : Choices) :
    (block i f c).filterMap occurrence = [(f,i)] := by
  have none : (effects i f c).filterMap occurrence = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro r h
    unfold effects at h
    split at h
    · contradiction
    · rcases List.mem_append.mp h with call | child
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp call
        rfl
      · split at child
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp child
          rfl
        · contradiction
  rw [block, List.filterMap_append, List.filterMap_cons, none]
  rfl

private theorem loop_starts (s : Scenario) (fs : List Frame) (i : Nat) :
    (loop s i fs).filterMap occurrence <+: fs.zipIdx i := by
  induction fs generalizing i with
  | nil => exact List.prefix_refl _
  | cons f fs ih =>
    rw [loop, List.filterMap_append, block_starts, List.zipIdx_cons]
    split
    · exact List.cons_prefix_cons.mpr ⟨rfl, ih _⟩
    · exact List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩

theorem occurrence_prefix {s : Scenario} {seen fs : List Frame} (h : seen <+: fs) (n : Nat) :
    (cut s seen n).filterMap occurrence <+: fs.zipIdx := by
  have initial : (startup s).filterMap occurrence = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro r hr
    obtain ⟨_, _, hx⟩ := List.mem_flatMap.mp hr
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    rfl
  apply ((List.take_prefix n (program s seen)).filterMap occurrence).trans
  have sub : seen.zipIdx <+: fs.zipIdx := by
    obtain ⟨extra, rfl⟩ := h
    rw [List.zipIdx_append]
    exact List.prefix_append _ _
  rw [program, List.filterMap_append, initial, List.nil_append]
  split
  · exact (loop_starts _ _ _).trans sub
  · exact List.nil_prefix

def Attribution (init : Initial) (s : Scenario) (fs : List Frame) (pre : List Event)
    (i : Inode) (k : Nat) (b : UInt8) : Prop :=
  (∃ id, i = .initial id ∧ (init.bytes id)[k]? = some b ∧ Untouched pre i k) ∨
  ∃ left writer right fd data n pos,
    pre = left ++ writer :: right ∧
    writer.op = some (.write fd data n) ∧
    Justified s fs left writer.request (.write fd data n) ∧
    writer.edit = .patch i pos (fragment data n) ∧
    ((pos ≤ k ∧ k - pos < min n chunkMax ∧ data[k - pos]? = some b) ∨
     (writer.prior.length ≤ k ∧ k < pos ∧ b = 0)) ∧
    Untouched right i k

private theorem producer {e : Event} {i : Inode} {k : Nat} {b : UInt8}
    (hit : e.impact i k = some (some b)) :
    ∃ fd data n pos, e.op = some (.write fd data n) ∧
      e.edit = .patch i pos (fragment data n) ∧
      ((pos ≤ k ∧ k - pos < min n chunkMax ∧ data[k - pos]? = some b) ∨
       (e.prior.length ≤ k ∧ k < pos ∧ b = 0)) := by
  unfold Event.impact at hit
  generalize eq : e.edit = edit at hit
  unfold Event.edit at eq
  split at eq
  · split at eq <;> subst edit <;> simp [Edit.impact] at hit
  · rename_i fd data n obj hop target
    dsimp only at eq
    split at eq
    · subst edit
      contradiction
    · subst edit
      simp only [Edit.impact] at hit
      split at hit
      · rename_i same
        subst i
        refine ⟨fd, data, n, obj.file.pos, hop, ?_, ?_⟩
        · rfl
        · split at hit
          · rename_i before
            split at hit
            · rename_i hole
              exact .inr ⟨hole, before, (Option.some.inj (Option.some.inj hit)).symm⟩
            · contradiction
          · rename_i after
            split at hit
            · rename_i within
              simp only [fragment, List.length_take] at within
              have bound : k - obj.file.pos < min n chunkMax := by omega
              rw [fragment, List.getElem?_take_of_lt bound] at hit
              exact .inl ⟨Nat.le_of_not_lt after, bound, Option.some.inj hit⟩
            · contradiction
      · contradiction
  · subst edit
    contradiction

theorem byte_origin (init : Initial) {s : Scenario} {seen fs : List Frame}
    (h : seen <+: fs) (n : Nat) {pre post : List Event} {e : Event} {rd : Read}
    (part : trace init s seen n = pre ++ e :: post) (read : e.read? = some rd)
    (j : Nat) (b : UInt8) (returned : rd.data[j]? = some b) :
    Attribution init s fs pre rd.file.inode (rd.file.pos+j) b := by
  have src := (read_source part read).2 j b returned
  rcases src with old | ⟨left, writer, right, eq, hit, clean⟩
  · exact .inl old
  · obtain ⟨fd, data, count, pos, op, patch, how⟩ := producer hit
    have split : trace init s seen n = left ++ writer :: (right ++ e :: post) := by
      rw [part, eq, List.append_assoc, List.cons_append]
    exact .inr ⟨left, writer, right, fd, data, count, pos, eq, op,
      effect_origin init h n split op, patch, how, clean⟩

structure Refined (init : Initial) (s : Scenario) (fs : List Frame) (es : List Event)
    : Prop extends Verified init s fs es where
  occurrences : (es.map Event.request).filterMap occurrence <+: fs.zipIdx
  effects : ∀ pre e post op, es = pre ++ e :: post → e.op = some op →
    Justified s fs pre e.request op
  direct : ∀ e ∈ es, ∀ i x rd fd, e.request = .direct i x → e.read? = some rd →
    rd.via = .descriptor fd →
    ∃ f a, fs[i]? = some f ∧ prepare f = some a ∧ ValidAction f a ∧
      a.tool = .readFile ∧ rd.file.openedAs = work a.first ∧ fd = 2 ∧ rd.want = chunkMax
  binding : ∀ pre e post rd, es = pre ++ e :: post → e.read? = some rd →
    BoundRead (run (boot init) (pre.map Event.request)) e rd
  bytes : ∀ pre e post rd, es = pre ++ e :: post → e.read? = some rd →
    ∀ j b, rd.data[j]? = some b → Attribution init s fs pre rd.file.inode (rd.file.pos+j) b

theorem prefix_refinement (init : Initial) {s : Scenario} {seen fs : List Frame}
    (h : seen <+: fs) (n : Nat) : Refined init s fs (trace init s seen n) where
  toVerified := prefix_provenance init h n
  occurrences := by rw [trace, requests]; exact occurrence_prefix h n
  effects _ _ _ _ := effect_origin init h n
  direct _ mem _ _ _ _ := direct_read init h n mem
  binding _ _ _ _ := read_binding
  bytes _ _ _ _ := byte_origin init h n

theorem wire_refinement (init : Initial) (s : Scenario) (fs : List Frame)
    (good : ∀ f ∈ fs, f.ok .command) (raw : Bytes) (received : raw <+: stream fs) (k n : Nat) :
    Refined init s fs (trace init s (drain .command k raw) n) :=
  prefix_refinement _ (drain_prefix _ _ _ good _ received) _

end JobChannel.Harness.Workspace
