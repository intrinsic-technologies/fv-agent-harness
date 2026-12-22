import Kernel.Proofs.WordCompareInline

namespace Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc.Inline
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

structure Selected (m : Ram) (p : Fin 16) (i : Nat) (v : Addr) : Prop where
  lower : i ≤ v.toNat
  upper : v.toNat < 32
  free : memLoad m (cell p v.toNat) 16 = 0
  before : ∀ j, i ≤ j → j < v.toNat → memLoad m (cell p j) 16 ≠ 0

def Exhausted (m : Ram) (p : Fin 16) (i : Nat) :=
  ∀ j, i ≤ j → j < 32 → memLoad m (cell p j) 16 ≠ 0

theorem search (m : Ram) (p : Fin 16) {i : Nat} (k : Nat) (count : i+k = 32) :
    let v := firstFree m (procAddr p) i k
    (v = -24 ∧ Exhausted m p i) ∨ Selected m p i v := by
  induction k generalizing i with
  | zero =>
    exact .inl ⟨rfl,fun j hj lt => by omega⟩
  | succ k ih =>
    have hi : i < 32 := by omega
    rw [firstFree]
    change let v := if memLoad m (cell p i) 16 = 0 then bump i else
                      firstFree m (procAddr p) (i+1) k
           (v = -24 ∧ Exhausted m p i) ∨ Selected m p i v
    by_cases hit : memLoad m (cell p i) 16 = 0
    · rw [ite_eq_left hit]
      have num : (bump i).toNat = i := addr_nat (by omega)
      exact .inr ⟨by omega,by rw [num]; exact hi,by rw [num]; exact hit,fun j hj lt => by omega⟩
    · rw [ite_eq_right hit]
      rcases ih (i := i+1) (by omega) with ⟨full,no⟩ | found
      · refine .inl ⟨full,?_⟩
        intro j lo lt
        by_cases atHead : i = j
        · exact atHead ▸ hit
        · exact no j (by omega) lt
      · refine .inr ⟨Nat.le_trans (Nat.le_succ _) found.lower,found.upper,found.free,?_⟩
        intro j lo lt
        by_cases atHead : i = j
        · exact atHead ▸ hit
        · exact found.before j (by omega) lt

variable {m : Ram} {p : Fin 16} {i : Nat} {v : Addr}

theorem selected (hi : i ≤ 32) (ok : value m p i ≠ -24) :
    Selected m p i (value m p i) := by
  rcases search m p (i := i) (32-i) (by omega) with h | h
  · exact False.elim (ok h.1)
  · exact h

theorem sign (af : Bool) (m : Ram) (p : Fin 16) (hi : i ≤ 32) :
    condHolds 8 (testSpec af (value m p i) (value m p i)) = decide (value m p i = -24) := by
  change (value m p i &&& value m p i).msb = _
  rw [BitVec.and_self]
  by_cases full : value m p i = -24
  · rw [full]; rfl
  · have lt := (selected hi full).upper
    rw [BitVec.msb_eq_decide,decide_eq_false full]
    exact decide_eq_false (by omega)

end Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc.Inline
