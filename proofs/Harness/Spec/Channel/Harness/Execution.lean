import Harness.Spec.Channel.Harness.Composition
import Harness.Spec.Channel.Harness.Transfer
import Harness.Spec.Channel.Harness.Isolation

set_option autoImplicit false
namespace JobChannel.Harness

abbrev Writes := List (Pipe × Bytes)

def emit : List Output → List Outcome → Writes
  | [], _ => []
  | o :: os, rs =>
    let x := send o.frame rs
    (o.pipe, x.sent) :: (if x.status = .complete then emit os x.rest else [])

def bytesOn (p : Pipe) (ws : Writes) : Bytes :=
  ws.flatMap fun w => if w.1 = p then w.2 else []

def expected (p : Pipe) (os : List Output) :=
  os.filterMap fun o => if o.pipe = p then some o.frame else none

def stream (frames : List Frame) := frames.flatMap Frame.bytes

theorem emitted_prefix (p : Pipe) (os : List Output) (rs : List Outcome) :
    bytesOn p (emit os rs) <+: stream (expected p os) := by
  induction os generalizing rs with
  | nil => exact List.prefix_refl _
  | cons o os ih =>
    obtain ⟨partition, full⟩ := send_partition o.frame rs
    have tail := ih (send o.frame rs).rest
    by_cases complete : (send o.frame rs).status = .complete
    · obtain ⟨rest, done⟩ := tail
      refine ⟨rest, ?_⟩
      by_cases m : o.pipe = p <;>
        simp [emit, bytesOn, expected, stream, complete, full complete, m, List.append_assoc] at done ⊢
      all_goals exact done
    · by_cases m : o.pipe = p
      · refine ⟨(send o.frame rs).pending ++ stream (expected p os), ?_⟩
        simp [emit, bytesOn, expected, stream, complete, m, ← List.append_assoc, partition]
      · simp [emit, bytesOn, complete, m]

def drain (p : Pipe) : Nat → Bytes → List Frame
  | 0, _ => []
  | k+1, raw =>
    match parse p raw with
    | .got f tail => f :: drain p k tail
    | _ => []

theorem drain_prefix (p : Pipe) (k : Nat) (frames : List Frame)
    (good : ∀ f ∈ frames, f.ok p) (raw : Bytes) (received : raw <+: stream frames) :
    drain p k raw <+: frames := by
  induction k generalizing frames raw with
  | zero => simp [drain]
  | succ k ih =>
    rw [drain]
    cases h : parse p raw with
    | invalid | partialFrame => simp
    | got f tail =>
      obtain ⟨unused, eq⟩ := received
      obtain ⟨ok, bytes⟩ := parse_exact h
      rw [bytes, List.append_assoc] at eq
      cases frames with
      | nil => simp [stream, Frame.bytes, Frame.header] at eq
      | cons g gs =>
        obtain ⟨head, rest⟩ := List.forall_mem_cons.mp good
        change f.bytes ++ (tail ++ unused) = g.bytes ++ stream gs at eq
        obtain ⟨rfl, part⟩ := encoding_unique ok head eq
        obtain ⟨extra, e⟩ := ih gs rest tail ⟨unused, part⟩
        exact ⟨extra, congrArg (List.cons f) e⟩

theorem complete_frames (cfg : Config) (net results : Bytes) (rs : List Outcome)
    (p : Pipe) (raw : Bytes) (k : Nat)
    (input : raw <+: bytesOn p (emit (agent cfg net results).writes rs)) :
    drain p k raw <+: expected p (agent cfg net results).writes := by
  have ok := (core_guarantees cfg net results).2.2
  apply drain_prefix _ _ _ _ _ (input.trans (emitted_prefix _ _ _))
  intro f h
  obtain ⟨o, hm, fromOutput⟩ := List.mem_filterMap.mp h
  split at fromOutput
  · rename_i he
    cases fromOutput
    rw [← he]
    exact ok _ hm
  · contradiction

end JobChannel.Harness
