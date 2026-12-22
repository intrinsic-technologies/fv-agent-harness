import Kernel.Proofs.IngressRunChecks
import Kernel.Proofs.IngressRunSitesChecksum
import Kernel.Proofs.IngressRunSitesTcp

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PacketFilter
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def carry (v : BitVec 32) : BitVec 32 := (v >>> 16) + (v &&& 0xffff#32)

def folded (v : BitVec 32) : BitVec 32 := (~~~(carry (carry v))) &&& 0xffff#32

private theorem carryEq (n : UInt32) :
    carry n.toBitVec = ((n &&& (0xffff : UInt32)) + (n >>> (16 : UInt32))).toBitVec := by
  rw [carry, BitVec.add_comm]
  rfl

private theorem lowClear (v : BitVec 32) :
    v &&& 0xffff#32 = 0 ↔ v.setWidth 16 = 0 := by
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj (x := v.setWidth 16),
    BitVec.toNat_and, BitVec.toNat_setWidth]
  change v.toNat &&& (2^16 - 1) = 0 ↔ v.toNat % 2^16 = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem foldedClear (n : UInt32) : folded n.toBitVec = 0 ↔ csumFold n = 0 := by
  rw [folded, carryEq, carryEq, lowClear, BitVec.setWidth_not (by decide : 16 ≤ 32),
    ← UInt16.toBitVec_inj]
  rfl

variable {D : Addr → Prop} {x y z : View} {pc : Addr} {a b : Word}

structure CarryOut (x : View) (pc : Addr) (acc : Word) (y : View) : Prop where
  ip : y.pc = pc
  accEq : low32 y.regs[10] = acc
  keep : KeepsRegs [0,10] x.regs y.regs
  ram : y.ram = x.ram

structure FoldOut (x : View) (pc : Addr) (mask : Word) (y : View) : Prop where
  ip : y.pc = pc
  maskEq : low32 y.regs[8] = mask
  keep : KeepsRegs [0,8,10] x.regs y.regs
  ram : y.ram = x.ram

theorem narrow16 (v : Word) : ((v.setWidth 64) >>> 16).setWidth 32 = v >>> 16 := by
  bv_kernel

theorem carryStep (D : Addr → Prop) (ip : x.pc = pc)
    (move : SlotModel.Site pc (PrepCert.Form.move32X 0x44 0xd0))
    (mask : SlotModel.Site (pc+3) (PrepPci.andEax 0xffff))
    (shift : SlotModel.Site (pc+3+5) (UserAlloc.shr32X 0x41 0xea 16))
    (add : SlotModel.Site (pc+3+5+4) (PrepMap.add32X 0x41 0xc2)) :
    Leaf D [pc,pc+3,pc+3+5,pc+3+5+4] x
      (CarryOut x (pc+3+5+4+3) (carry (low32 x.regs[10]))) := by
  apply Leaf.atPc ip
  refine .issue move rfl trivial (fun _ => rfl) fun _ =>
    .issue mask rfl trivial (fun _ => rfl) fun _ =>
    .issue shift rfl trivial (fun _ => rfl) fun _ =>
    .issue add rfl trivial (fun _ => rfl) fun _ => .done ⟨rfl,?_,?_,rfl⟩
  · direct_regs [low32,carry,PrepCert.Form.move32X,PrepPci.andEax,UserAlloc.shr32X,
      PrepMap.add32X,and_value,shr_value,narrow16,BitVec.setWidth_setWidth_of_le]
  · intro j hj ne
    simp at ne
    direct_regs [PrepCert.Form.move32X,PrepPci.andEax,UserAlloc.shr32X,
      PrepMap.add32X,Ne.symm ne.1,Ne.symm ne.2]

theorem finishFold (D : Addr → Prop) (ip : x.pc = pc)
    (inv : SlotModel.Site pc (UserCopy.not32X 0x41 0xd2))
    (mask : SlotModel.Site (pc+3) (andImm32X 0x41 0xe2 0xffff))
    (merge : SlotModel.Site (pc+3+7) (PrepPci.or32X 0x45 0xd0)) :
    Leaf D [pc,pc+3,pc+3+7] x (FoldOut x (pc+3+7+3)
      (low32 x.regs[8] ||| ((~~~low32 x.regs[10]) &&& 0xffff#32))) := by
  apply Leaf.atPc ip
  refine .issue inv rfl trivial (fun _ => rfl) fun _ =>
    .issue mask rfl trivial (fun _ => rfl) fun _ =>
    .issue merge rfl trivial (fun _ => rfl) fun _ => .done ⟨rfl,?_,?_,rfl⟩
  · direct_regs [low32,UserCopy.not32X,notSpec,andImm32X,PrepPci.or32X,and_value,
      BitVec.setWidth_setWidth_of_le]
  · intro j hj ne
    simp at ne
    direct_regs [UserCopy.not32X,andImm32X,PrepPci.or32X,Ne.symm ne.2.1,Ne.symm ne.2.2]

end Kernel.Proofs.Direct.IngressFilter
