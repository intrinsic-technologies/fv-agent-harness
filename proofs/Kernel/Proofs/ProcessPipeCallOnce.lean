import Kernel.Proofs.ProcessPipeCallAttribution
import Kernel.Proofs.ProcessPipeCallMeasure

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView Kernel.Proofs.Direct.PrepCopy
set_option autoImplicit false

variable {s : TraceStates} {k j l t u old new n : Nat} {p : Rings.Pipe}
  {m : Ram} {w v : Bool} {xs ys : List UInt8}

def OneChange (s : TraceStates) (p : Rings.Pipe) (old new j l : Nat) : Prop :=
  ∀ t, j ≤ t → t < l → Rings.count s (t+1) p ≠ Rings.count s t p →
    Rings.count s t p = old ∧ Rings.count s (t+1) p = new

theorem OneChange.after (h : OneChange s p old new j l)
    (lo : j ≤ t) (step : t < l)
    (changed : Rings.count s (t+1) p ≠ Rings.count s t p)
    (past : t < u) (hi : u ≤ l) : Rings.count s u p = new := by
  obtain ⟨before,last⟩ := h t lo step changed
  have ne : new ≠ old := by rw [← last,← before]; exact changed
  induction u with
  | zero => omega
  | succ u ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ past) with lt | rfl
    · have prev := ih lt (by omega)
      by_cases eq : Rings.count s (u+1) p = Rings.count s u p
      · exact eq.trans prev
      exact (ne (prev.symm.trans (h u (by omega) hi eq).1)).elim
    exact last

theorem OneChange.unique (h : OneChange s p old new j l)
    (lt : j ≤ t) (ht : t < l) (lu : j ≤ u) (hu : u < l)
    (ct : Rings.count s (t+1) p ≠ Rings.count s t p)
    (cu : Rings.count s (u+1) p ≠ Rings.count s u p) : t = u := by
  rcases Nat.lt_trichotomy t u with earlier | rfl | later
  · exact (cu ((h u lu hu cu).2.trans (h.after lt ht ct earlier (by omega)).symm)).elim
  · rfl
  exact (ct ((h t lt ht ct).2.trans (h.after lu hu cu later (by omega)).symm)).elim

theorem commitChanged (c : Commit s k t p w xs) :
    Rings.count s (t+1) p ≠ Rings.count s t p := by
  have ne := (changed c.2).2
  rw [← Nat.add_assoc,Nat.add_sub_of_le c.1] at ne
  exact Ne.symm ne

theorem OneChange.once (h : OneChange s p old new j l)
    (lt : j ≤ t) (ht : t < l) (lu : j ≤ u) (hu : u < l)
    (ct : Commit s k t p w xs) (cu : Commit s k u p v ys) : t = u :=
  h.unique lt ht lu hu (commitChanged ct) (commitChanged cu)

theorem OneChange.locate (h : OneChange s p old new j l) (le : j ≤ l)
    (changed : Rings.count s l p ≠ Rings.count s j p) :
    ∃ t, j ≤ t ∧ t < l ∧ Rings.count s t p = old ∧ Rings.count s (t+1) p = new ∧
      Rings.count s (t+1) p ≠ Rings.count s t p := by
  have found : ∃ t, j ≤ t ∧ t < l ∧ Rings.count s (t+1) p ≠ Rings.count s t p := by
    clear h
    induction l with
    | zero => exact (changed (by rw [Nat.le_zero.mp le])).elim
    | succ l ih =>
      have lo : j ≤ l := by
        apply Nat.le_of_not_gt
        intro bad
        exact changed (by rw [show j = l+1 by omega])
      by_cases eq : Rings.count s (l+1) p = Rings.count s l p
      · obtain ⟨r,a,b,c⟩ := ih lo (fun e => changed (eq.trans e))
        exact ⟨r,a,by omega,c⟩
      exact ⟨l,lo,Nat.lt_succ_self _,eq⟩
  obtain ⟨t,lo,hi,ne⟩ := found
  obtain ⟨pre,post⟩ := h t lo hi ne
  exact ⟨t,lo,hi,pre,post,ne⟩

end Kernel.Proofs.Direct.ProcessPipeCall
