import Harness.Spec.Channel.Harness.Workspace.Dispatch

set_option autoImplicit false
namespace JobChannel.Harness.Workspace
open Tools

def Authorized (s : Scenario) (fs : List Frame) : Request → Prop
  | .setup i x => ∃ f, s.files[i]? = some f ∧ x ∈ install f (s.setup i)
  | .start i f => fs[i]? = some f
  | .direct i x =>
      ∃ f a, fs[i]? = some f ∧ prepare f = some a ∧ ValidAction f a ∧ x ∈ invoke a (s.command i)
  | .child i pid x =>
      ∃ f a, fs[i]? = some f ∧ prepare f = some a ∧ ValidAction f a ∧ a.tool = .run ∧
        launched a (s.command i) = true ∧ (pid, x) ∈ (s.command i).children
  | .result i r t =>
      ∃ f, fs[i]? = some f ∧ r = reply f (s.command i) ∧ t = send r (s.command i).outcomes ∧
        t.sent <+: r.bytes ∧ (t.status = .complete → t.sent = r.bytes)

def Ordered (qs : List Request) := qs.Pairwise fun x y => x.rank ≤ y.rank

private theorem in_block {i : Nat} {f : Frame} {c : Choices} {r : Request}
    (h : r ∈ block i f c) : r.rank = i+1 := by
  simp only [block, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (rfl | h) | rfl
  · rfl
  · unfold effects at h
    split at h
    · contradiction
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
        rfl
      · split at h
        · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
          rfl
        · contradiction
  · rfl

private theorem block_origin {s : Scenario} {fs : List Frame} {i : Nat} {f : Frame}
    (found : fs[i]? = some f) {r : Request} (h : r ∈ block i f (s.command i)) :
    Authorized s fs r := by
  simp only [block, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (rfl | h) | rfl
  · exact found
  · unfold effects at h
    split at h
    · contradiction
    · rename_i a ha
      rcases List.mem_append.mp h with h | h
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
        exact ⟨f, a, found, ha, prepare_safe ha, hx⟩
      · split at h
        · rename_i ok
          obtain ⟨⟨pid,x⟩, hx, rfl⟩ := List.mem_map.mp h
          have run : a.tool = .run := by
            simp [launched] at ok
            exact ok.1.1.1.1
          exact ⟨f, a, found, ha, prepare_safe ha, run, ok, hx⟩
        · contradiction
  · have t := send_partition (reply f (s.command i)) (s.command i).outcomes
    exact ⟨f, found, rfl, rfl, ⟨_, t.1⟩, t.2⟩

private theorem loop_index {s : Scenario} {fs : List Frame} {i : Nat} {r : Request}
    (h : r ∈ loop s i fs) :
    ∃ j f, fs[j]? = some f ∧ r ∈ block (i+j) f (s.command (i+j)) := by
  induction fs generalizing i with
  | nil => simp [loop] at h
  | cons f fs ih =>
    rw [loop] at h
    rcases List.mem_append.mp h with hx | hx
    · exact ⟨0, f, rfl, hx⟩
    · split at hx
      · obtain ⟨j, g, found, b⟩ := ih hx
        exact ⟨j+1, g, found, by rwa [show i+(j+1) = i+1+j by omega]⟩
      · contradiction

private theorem loop_order (s : Scenario) (fs : List Frame) (i : Nat) :
    Ordered (loop s i fs) := by
  induction fs generalizing i with
  | nil => simp [loop, Ordered]
  | cons f fs ih =>
    rw [loop]
    apply List.pairwise_append.mpr
    refine ⟨?_, ?_, ?_⟩
    · apply List.pairwise_iff_getElem.mpr
      intro j k hj hk _
      rw [in_block (List.getElem_mem hj), in_block (List.getElem_mem hk)]
      exact Nat.le_refl _
    · split
      · exact ih _
      · exact List.Pairwise.nil
    · intro x hx y hy
      split at hy
      · obtain ⟨j, g, _, b⟩ := loop_index hy
        rw [in_block hx, in_block b]
        omega
      · contradiction

private theorem startup_origin {s : Scenario} {fs : List Frame} {r : Request}
    (h : r ∈ startup s) : Authorized s fs r ∧ r.rank = 0 := by
  obtain ⟨⟨f, i⟩, pos, hm⟩ := List.mem_flatMap.mp h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  exact ⟨⟨f, List.mem_zipIdx_iff_getElem?.mp pos, hx⟩, rfl⟩

theorem program_order (s : Scenario) (fs : List Frame) : Ordered (program s fs) := by
  unfold program
  apply List.pairwise_append.mpr
  refine ⟨?_, ?_, ?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro j k hj hk _
    rw [(startup_origin (fs := fs) (List.getElem_mem hj)).2]
    exact Nat.zero_le _
  · split
    · exact loop_order _ _ _
    · exact List.Pairwise.nil
  · intro x hx y _
    rw [(startup_origin (fs := fs) hx).2]
    exact Nat.zero_le _

theorem prefix_origin {s : Scenario} {seen fs : List Frame} (h : seen <+: fs) (n : Nat) :
    Ordered (cut s seen n) ∧ ∀ r ∈ cut s seen n, Authorized s fs r := by
  have sub : cut s seen n <+: program s seen := List.take_prefix _ _
  refine ⟨List.Pairwise.sublist sub.sublist (program_order _ _), ?_⟩
  intro r hr
  have mem := sub.subset hr
  unfold program at mem
  rcases List.mem_append.mp mem with before | after
  · exact (startup_origin before).1
  · split at after
    · obtain ⟨j, f, found, b⟩ := loop_index after
      rw [Nat.zero_add] at b
      apply block_origin _ b
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp found
      exact List.prefix_iff_getElem?.mp h j hj
    · contradiction

end JobChannel.Harness.Workspace
