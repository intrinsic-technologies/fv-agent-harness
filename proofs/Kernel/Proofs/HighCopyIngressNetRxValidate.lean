import Kernel.Proofs.HighCopyIngressNetRxCheckSites
import Kernel.Proofs.NetRunPhase
import Kernel.Proofs.LoaderBoundaryAvoid

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Rx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

def RxStamp (S : Addr → Form → Prop) : Prop :=
  ∀ pc op, SlotModel.Site pc op → (pc == 0x202310) = false →
    (∀ s : X86.State Unit, (op.book s).MXCSR = s.MXCSR) →
    (pc == 0x205b90) = false → S pc op

theorem idPass {id : Nat} (small : id < 32) :
    condHolds 7 (cmpSpec (bump id) 31) = false := by
  rw [Direct.PrepParams.cmp_ja]
  change decide (31 < id % 2^64) = false
  exact decide_eq_false (by omega)

theorem lenPass {len : Nat} (nonempty : 0 < len) (fits : len ≤ 2048) (af : Bool) :
    condHolds 4 (testSpec af ((bump len).setWidth 16) ((bump len).setWidth 16)) = false := by
  rw [Direct.PrepParams.test_je]
  simp only [beq_eq_false_iff_ne]
  intro eq
  have same := congrArg BitVec.toNat eq
  change len % 2^64 % 2^16 = 0 at same
  omega

theorem rangePass {off len : Nat} (fits : off + len ≤ 2048) :
    condHolds 3 (cmpSpec (leaSpec 32 (bump off + bump len))
      2049#32) = false := by
  rw [Direct.PrepParams.cmp_jae,bump_add]
  change decide (2049 ≤ (off + len) % 2^64 % 2^32) = false
  exact decide_eq_false (by omega)

structure CheckedRange (x y : View) : Prop where
  pc : y.pc = 0x20977a
  keep : KeepsRegs [8] x.regs y.regs
  mem : y.ram = x.ram

theorem validate {S : Addr → Form → Prop} {P : Addr → Prop} {x : View} {c : RxCompletion}
    (stamp : RxStamp S) (ip : x.pc = 0x209756)
    (id : x.regs[14] = bump c.id) (len : x.regs[3] = bump c.len)
    (off : x.regs[1] = bump c.metadata.offset.toNat)
    (small : c.id < 32) (nonempty : 0 < c.len) (fits : c.metadata.offset.toNat + c.len ≤ 2048) :
    AvoidCert P S 7 x (CheckedRange x) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (stamp _ _ ip209756 rfl (fun _ => rfl) rfl) with [id]
  refine AvoidCert.jcc32 (stamp _ _ ip20975a rfl (fun _ => rfl) rfl)
    0x2097fd 0x209760 rfl rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  erw [idPass small]
  simp only [Bool.false_eq_true,ite_false]
  slot_avoid_step (stamp _ _ ip209760 rfl (fun _ => rfl) rfl) with [testBx,len]
  refine AvoidCert.jcc32 (stamp _ _ ip209763 rfl (fun _ => rfl) rfl)
    0x2097fd 0x209769 rfl rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  erw [lenPass nonempty (by omega)]
  simp only [Bool.false_eq_true,ite_false]
  slot_avoid_step (stamp _ _ ip209769 rfl (fun _ => rfl) rfl) with [Direct.PrepMap.lea32X,off,len]
  slot_avoid_step (stamp _ _ ip20976d rfl (fun _ => rfl) rfl) with [Direct.PrepMap.cmpImm32X]
  refine AvoidCert.jcc32 (stamp _ _ ip209774 rfl (fun _ => rfl) rfl)
    0x2097fd 0x20977a rfl rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  erw [rangePass fits]
  apply AvoidCert.done
  refine ⟨rfl,?_,rfl⟩
  intro j hj away
  simp at away
  simp [Ne.symm away]

end Kernel.Proofs.Direct.SlotModel.NetRun.Rx
