import Kernel.Proofs.UserMapRunSmall
import Kernel.Proofs.UserImageRunCapacity
import X86Proofs.Refine.Lemma.Masks

namespace Kernel.Proofs.Direct.UserAlloc
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable
open X86Proofs.Refine.Masks
set_option autoImplicit false
set_option maxHeartbeats 1200000

def pageUp (n : Addr) : Addr := (n + 0xfff) &&& 0xfffffffffffff000
def hugeUp (n : Addr) : Addr := (n + 0x1fffff) &&& 0xffffffffffe00000

theorem pageUp_nat (n : Addr) (bound : n.toNat ≤ 0x4000000) :
    (pageUp n).toNat = 4096 * ((n.toNat + 4095) / 4096) := by
  rw [pageUp,BitVec.toNat_and]
  change (n + 0xfff#64).toNat &&& (2^64 - 2^12) = _
  rw [and_two_pow_sub_two_pow _ 64 12 (by decide), BitVec.toNat_add]
  simp only [BitVec.reduceToNat]
  omega

theorem hugeUp_nat (n : Addr) (bound : n.toNat ≤ 32 * 2^30) :
    (hugeUp n).toNat = 0x200000 * ((n.toNat + 0x1fffff) / 0x200000) := by
  rw [hugeUp,BitVec.toNat_and]
  change (n + 0x1fffff#64).toNat &&& (2^64 - 2^21) = _
  rw [and_two_pow_sub_two_pow _ 64 21 (by decide), BitVec.toNat_add]
  simp only [BitVec.reduceToNat]
  omega

variable {a n : Addr} {i : Fin 16}

theorem pageUp_range (sm : UserMap.Small a) (al : a.toNat % 4096 = 0)
    (nz : n ≠ 0) (endpt : a.toNat + n.toNat ≤ 0x104000000) :
    0 < (pageUp n).toNat ∧ (pageUp n).toNat % 4096 = 0 ∧
    a.toNat + (pageUp n).toNat ≤ 0x104000000 := by
  unfold UserMap.Small at sm
  have pos : 0 < n.toNat := Nat.pos_of_ne_zero fun z => nz (BitVec.eq_of_toNat_eq z)
  rw [pageUp_nat n (by omega)]
  omega

theorem huge_aligned : ∀ s : Fin 16, hugeBytes s % 0x200000 = 0 := by decide +kernel

theorem hugeUp_range (lo : 0x200000000 ≤ a.toNat) (al : a.toNat % 0x200000 = 0)
    (nz : n ≠ 0) (endpt : a.toNat + n.toNat ≤ 0x200000000 + hugeBytes i) :
    0 < (hugeUp n).toNat ∧ (hugeUp n).toNat % 0x200000 = 0 ∧
    a.toNat + (hugeUp n).toNat ≤ 0x200000000 + hugeBytes i := by
  have pos : 0 < n.toNat := Nat.pos_of_ne_zero fun z => nz (BitVec.eq_of_toNat_eq z)
  have bound : hugeBytes i ≤ 32 * 2^30 := Nat.min_le_left _ _
  have aligned := huge_aligned i
  rw [hugeUp_nat n (by omega)]
  omega

end Kernel.Proofs.Direct.UserAlloc
