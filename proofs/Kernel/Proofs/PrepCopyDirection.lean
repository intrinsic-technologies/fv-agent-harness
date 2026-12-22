import Kernel.Proofs.PrepCopyLoop
import X86Proofs.Instructions.Dec.Operation

namespace Kernel.Proofs.Direct.PrepCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {k n : Nat}

theorem direction (d a : Addr) : condHolds 3 (cmpSpec d a) = decide (a.toNat ≤ d.toNat) := by
  change (!decide (d.toNat < a.toNat)) = _
  by_cases lt : d.toNat < a.toNat
  · rw [decide_eq_true lt,decide_eq_false (Nat.not_le.mpr lt)]
    rfl
  · rw [decide_eq_false lt,decide_eq_true (Nat.le_of_not_lt lt)]
    rfl

theorem remaining (hi : k < n) : bump (n-k) - 1 = bump (n-(k+1)) := by
  have eq : n-k = n-(k+1)+1 := by omega
  rw [eq,← bump_next]
  exact BitVec.add_sub_cancel _ 1

theorem reverse_ea (a : Addr) (hi : k < n) :
    a + bump (n-k) + 0xffffffffffffffff#64 = a + bump (n-(k+1)) := by
  rw [BitVec.add_assoc,← remaining hi,BitVec.sub_eq_add_neg]
  rfl

theorem decrement (f : StatusFlags) (hi : k < n) :
    (decSpec f (bump (n-k))).1 = bump (n-(k+1)) :=
  remaining hi

theorem reverse_branch (body stop : Addr) (f : StatusFlags) (hi : k < n) (hn : n < 2^64) :
    (if condHolds 5 (decSpec f (bump (n-k))).2 then body else stop) =
      next body stop n (k+1) := by
  change (if (!(bump (n-k) - 1 == 0)) then body else stop) = _
  rw [remaining hi]
  by_cases h : k+1 = n
  · simp [next,h,bump]
  · have ne := bump_ne (n := n-(k+1)) (by omega) (by omega)
    rw [beq_eq_false_iff_ne.mpr ne]
    simp [next,h]

end Kernel.Proofs.Direct.PrepCopy
