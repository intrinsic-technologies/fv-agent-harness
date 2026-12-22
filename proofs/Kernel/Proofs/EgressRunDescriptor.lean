import X86Proofs.Core.BvKernel.Tactic
import Kernel.Spec.Guarantees.Tx

namespace Kernel.Proofs.Direct.EgressRun
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem descriptor_addr (p : Nat) :
    0x1604000#64 + (((BitVec.ofNat 8 p).setWidth 32 <<< 4).setWidth 64) =
      Tx.descriptorAtRank p := by
  rw [Tx.descriptorAtRank, BitVec.ofNat_add]
  apply congrArg (fun x => 0x1604000#64 + x)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

private theorem pack (x : BitVec 32) (len : BitVec 11) :
    (((x &&& 0x100) <<< 16) ||| len.setWidth 32) ^^^ 0x1d000000#32 =
      0x1c000000#32 + ((1#1 - x.extractLsb' 8 1).setWidth 32 <<< 24) + len.setWidth 32 := by
  bv_kernel

theorem descriptor_ctrl (p : Nat) (len : BitVec 32) (bound : len.toNat ≤ 1514) :
    (((((BitVec.ofNat 32 p &&& 0x100) <<< 16) ||| len) ^^^ 0x1d000000#32).toNat) =
      0x1c000000 + (1 - (p / 256) % 2) * 2 ^ 24 + len.toNat := by
  have short : (len.setWidth 11).setWidth 32 = len := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    omega
  have bits := pack (BitVec.ofNat 32 p) (len.setWidth 11)
  rw [short] at bits
  rw [bits]
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  omega

theorem descriptor_tail (p : Nat) :
    ((((BitVec.ofNat 16 p).setWidth 32 + 1#32).setWidth 16).setWidth 32).toNat =
      (p + 1) % 65536 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem tail_ne_sentinel (p : Nat) :
    ((p + 1) % 65536).toUInt32 ≠ Ena.sentinel := by
  intro h
  have eq := congrArg UInt32.toNat h
  change ((p + 1) % 65536) % 4294967296 = 4294967295 at eq
  omega

end Kernel.Proofs.Direct.EgressRun
