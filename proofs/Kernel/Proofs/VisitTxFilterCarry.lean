import Kernel.Proofs.IngressRunFold

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.PacketFilter
open Direct.IngressFilter (Word carry folded foldedClear)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem carryNat (v : Word) :
    (carry v).toNat = v.toNat / 65536 + v.toNat % 65536 := by
  have := v.isLt
  rw [carry,BitVec.toNat_add,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    BitVec.toNat_and]
  change (v.toNat / 65536 + (v.toNat &&& (2^16-1))) % 2^32 = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega : v.toNat / 65536 + v.toNat % 2^16 < 2^32)]

theorem carryShort (v : Word) (short : v.toNat < 65536) : carry v = v := by
  rw [← BitVec.toNat_inj,carryNat,Nat.div_eq_of_lt short,Nat.mod_eq_of_lt short,Nat.zero_add]

theorem carryBound (v : Word) : (carry (carry v)).toNat < 65536 := by
  have := v.isLt
  rw [carryNat,carryNat]
  omega

theorem carryCheck (u : UInt32) :
    carry (carry u.toBitVec) = 0xffff ↔ csumFold u = 0 := by
  rw [← foldedClear,folded]
  have h := carryBound u.toBitVec
  generalize carry (carry u.toBitVec) = a at h ⊢
  have fit : a = (a.setWidth 16).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,Nat.mod_eq_of_lt h,
      Nat.mod_eq_of_lt a.isLt]
  rw [fit]
  bv_kernel

theorem lowWord (v : Word) :
    (v.setWidth 16).setWidth 32 = v &&& 0xffff#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,BitVec.toNat_and]
  change v.toNat % 2^16 % 2^32 = v.toNat &&& (2^16 - 1)
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega : v.toNat % 2^16 < 2^32)]

def rounds (v : Word) : Nat :=
  if v.toNat < 65536 then 0 else if 65535 < (carry v).toNat then 2 else 1

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
