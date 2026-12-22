import Harness.Spec.Channel.Harness.Traffic

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace JobChannel.Harness.Traffic.Atomic
open Isolation

def splitRecord (b : Bytes) : List Bytes :=
  if _h : b = [] then [] else b.take (count b) :: splitRecord (b.drop (count b))
termination_by b.length
decreasing_by
  have pos := (count_bounds _h).1
  have len := List.length_pos_iff.mpr _h
  rw [List.length_drop]
  omega

def Good (b : Bytes) := 0 < b.length ∧ b.length ≤ chunkMax

theorem pieces (b : Bytes) : (splitRecord b).flatten = b ∧ ∀ x ∈ splitRecord b, Good x := by
  induction b using (measure (fun b : Bytes => b.length)).wf.induction with
  | h b ih =>
    by_cases empty : b = []
    · subst b; rw [splitRecord]; simp
    obtain ⟨pos,bound,len⟩ := count_bounds empty
    have someBytes := List.length_pos_iff.mpr empty
    obtain ⟨exactBytes,size⟩ := ih (b.drop (count b))
      (show (b.drop (count b)).length < b.length by rw [List.length_drop]; omega)
    rw [splitRecord]
    simp only [empty,↓reduceDIte,List.flatten_cons,exactBytes,List.take_append_drop]
    refine ⟨True.intro,?_⟩
    rw [List.forall_mem_cons]
    refine ⟨?_,size⟩
    unfold Good
    rw [List.length_take,Nat.min_eq_left len]
    exact ⟨pos,bound⟩

end JobChannel.Harness.Traffic.Atomic
