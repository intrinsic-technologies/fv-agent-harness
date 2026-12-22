import Kernel.Proofs.UserMapRunSmallMath
import Kernel.Proofs.PrepParamsBranches
import Kernel.Proofs.UserMapRunTranslate

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {s : Fin 16} {va : Addr}

theorem Large.inside (h : Large s va) : hugePageInside s (largeBase s va) :=
  (base2M_geometry s h.fit).2.1

theorem Large.low (h : Large s va) : (largeBase s va).extractLsb' 0 21 = 0 := by
  have al : (largeBase s va).toNat % 0x200000 = 0 := h.inside.1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb',al]

theorem Large.mask (h : Large s va) :
    (largeBase s va ||| 0xe7#64) &&& 0xffffffffff000#64 = largeBase s va := by
  have cap : (largeBase s va).toNat < 2^52 := (base2M_geometry s h.fit).2.2
  have low := h.low
  have high : (largeBase s va).extractLsb' 52 12 = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb',Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt cap]
  bv_kernel

theorem Large.aligned (h : Large s va) (af : Bool) :
    condHolds 5#4 (testSpec af ((largeBase s va ||| 0xe7#64).setWidth 32)
      0x1ff000#32) = false := by
  have low := h.low
  change (!(((largeBase s va ||| 0xe7#64).setWidth 32 &&& 0x1ff000#32) == 0)) = false
  bv_kernel

theorem Large.lower (h : Large s va) :
    condHolds 2#4 (cmpSpec (largeBase s va) (c6iMetalLayout.slotBase s + 0x4000000#64)) = false := by
  change decide ((largeBase s va).toNat < (c6iMetalLayout.slotBase s + 0x4000000#64).toNat) = false
  have lo : (c6iMetalLayout.slotBase s).toNat + 0x4000000 ≤ (largeBase s va).toNat :=
    h.inside.2.1
  rw [addr_sum _ _ (by omega)]
  exact decide_eq_false (Nat.not_lt_of_le lo)

theorem Large.upper (h : Large s va) :
    condHolds 6#4 (cmpSpec (largeBase s va + 0x200000#64)
      (bump (c6iMetalLayout.slotSize s) + c6iMetalLayout.slotBase s)) = true := by
  have bound : (largeBase s va).toNat + 0x200000 ≤
      (c6iMetalLayout.slotBase s).toNat + c6iMetalLayout.slotSize s := h.inside.2.2
  have cap : (largeBase s va).toNat < 2^52 := (base2M_geometry s h.fit).2.2
  have jbe (a b : Addr) : condHolds 6#4 (cmpSpec a b) = decide (a.toNat ≤ b.toNat) :=
    PrepParams.cmp_jbe a b
  rw [jbe,slot_end,addr_sum _ _ (by omega)]
  exact decide_eq_true bound

theorem Large.combine (h : Large s va) :
    largeBase s va ||| (va.setWidth 32 &&& 0x1fffff#32).setWidth 64 =
      largeBase s va + bump (va.toNat % hugePageSize) := by
  have low := h.low
  have rem : bump (va.toNat % hugePageSize) = (va.extractLsb' 0 21).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb',bump,hugePageSize]
  rw [rem]
  bv_kernel

end Kernel.Proofs.Direct.UserMap
