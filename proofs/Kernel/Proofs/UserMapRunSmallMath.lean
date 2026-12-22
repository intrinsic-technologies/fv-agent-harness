import Kernel.Proofs.UserMapRunSmall

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {va : Addr} {s : Fin 16}

theorem Small.mask (h : Small va) (s : Fin 16) :
    (frameBase s va ||| 0x67#64) &&& 0xffffffffff000#64 = frameBase s va := by
  have al := (h.frame_inside s).1
  have cap : (frameBase s va).toNat < 2^52 := (base4K_geometry s h.dir_lt (idx va)).2.2
  have low : (frameBase s va).extractLsb' 0 12 = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb',al]
  have high : (frameBase s va).extractLsb' 52 12 = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb',Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt cap]
  bv_kernel

theorem Small.lower (h : Small va) (s : Fin 16) :
    condHolds 2#4 (cmpSpec (frameBase s va) (c6iMetalLayout.slotBase s)) = false := by
  change decide ((frameBase s va).toNat < (c6iMetalLayout.slotBase s).toNat) = false
  exact decide_eq_false (Nat.not_lt_of_le (h.frame_inside s).2.1)

theorem slot_end (s : Fin 16) :
    (bump (c6iMetalLayout.slotSize s) + c6iMetalLayout.slotBase s).toNat =
      (c6iMetalLayout.slotBase s).toNat + c6iMetalLayout.slotSize s := by
  rw [BitVec.add_comm]
  have : (c6iMetalLayout.slotBase s).toNat + c6iMetalLayout.slotSize s ≤ 2^38 :=
    (c6iMetalLayout_slotBounds s).2.1
  exact addr_sum _ _ (by omega)

theorem Small.upper (h : Small va) (s : Fin 16) :
    condHolds 3#4 (cmpSpec (frameBase s va)
      (bump (c6iMetalLayout.slotSize s) + c6iMetalLayout.slotBase s)) = false := by
  change (!decide ((frameBase s va).toNat <
    (bump (c6iMetalLayout.slotSize s) + c6iMetalLayout.slotBase s).toNat)) = false
  have bound : (frameBase s va).toNat + 4096 ≤
      (c6iMetalLayout.slotBase s).toNat + c6iMetalLayout.slotSize s := (h.frame_inside s).2.2
  rw [slot_end,decide_eq_true (by omega)]
  rfl

theorem Small.combine (h : Small va) (s : Fin 16) :
    ((va.setWidth 32 &&& 0xfff#32).setWidth 64 ||| frameBase s va) =
      c6iMetalLayout.slotBase s + (va-0x100000000) := by
  have al := (h.frame_inside s).1
  have low : (frameBase s va).extractLsb' 0 12 = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb',al]
  have rem : BitVec.ofNat 64 (va.toNat % 4096) = (va.extractLsb' 0 12).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb']
  rw [h.pa_eq,rem]
  bv_kernel

end Kernel.Proofs.Direct.UserMap
