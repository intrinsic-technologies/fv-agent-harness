import Kernel.Proofs.ProcessFilesOpenHead
import Kernel.Proofs.ProcessFilesOpenEffectParent

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Effect
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {K : Addr → Prop} {x : View} {i : Nat}

theorem zTest {n : Nat} (af : Bool) (a b : BitVec n) :
    condHolds 4 (testSpec af a b) = (a &&& b == 0) := rfl

def request (flags acc : Addr) : BitVec 32 :=
  (if acc.setWidth 32 = 1 then 0 else 4) +
  (if acc.setWidth 32 ≠ 0 ∨ flags.setWidth 32 &&& 0x200 ≠ 0 then 2 else 0)

theorem kindTest (hi : i < 256) (pc : x.pc = 0x203d08)
    (cx : x.regs[1] = (BitVec.ofNat 32 i).setWidth 64) :
    OtherCert K 5 x (fun y => (y.pc = if Open.Mode.bits x.ram i = 0x4000 then 0x203d25 else 0x203de1) ∧
      y.regs[1] = BitVec.ofNat 64 (8296*i) ∧ KeepsRegs [0,1] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ OpenGap.ip203d08 rfl unchanged rfl) with [cx,Open.Mode.scale hi,Direct.Form.mulImm32,Direct.Form.mul_value]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ Open.ip203d0f rfl unchanged rfl) with []
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ Open.ip203d14 rfl unchanged rfl) with
    [Direct.EntryRestore.Nic.Wait.mask,Open.Mode.modeEa,Direct.UserMap.and_value]
  · (try rw [cx]); (try rw [si]); (try rw [uidEa]); (try rw [Open.Mode.modeEa]); (try rw [nlinkEa])
    exact ((FsRecovery.Inode.inode hi).sub 16 4 (by decide)).mono fun _ => Workspace.input
  slot_avoid_step (markOther _ _ Open.ip203d1a rfl unchanged rfl) with [Direct.PrepPci.cmpEax]
  all_goals try exact trivial
  refine AvoidCert.jcc32 (markOther _ _ OpenGap.ip203d1f rfl unchanged rfl) 0x203de1 0x203d25
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,by simp,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,neq_branch,Bool.not_eq_true',beq_eq_false_iff_ne,ite_not]
    unfold Open.Mode.bits KernelObjects.Ramfs.inoMode
    rw [BitVec.and_comm] <;> rfl
  · intro j hj keep
    simp at keep
    simp only [Vector.getElem_set,eq_false (show (0:Nat) ≠ j by omega),eq_false (show (1:Nat) ≠ j by omega),↓reduceIte]

theorem truncTest (pc : x.pc = 0x203d25) :
    OtherCert K 4 x (fun y => (y.pc = if x.regs[3].setWidth 32 &&& 0x200 = 0 then 0x203d3a else 0x203e30) ∧
      y.regs[0] = 0xffffffffffffffeb ∧ y.regs[6] = 0 ∧ KeepsRegs [0,6] x.regs y.regs ∧
      y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ OpenGap.ip203d25 rfl unchanged rfl) with [Direct.Form.xor32]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203d27 rfl unchanged rfl) with []
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203d2e rfl unchanged rfl) with [Direct.UserMap.test32Imm32]
  all_goals try exact trivial
  refine AvoidCert.jcc32 (markOther _ _ OpenGap.ip203d34 rfl unchanged rfl) 0x203e30 0x203d3a
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,by simp,by simp,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,nzTest,Bool.not_eq_true',beq_eq_false_iff_ne,ite_not] <;> rfl
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

theorem accessTest (pc : x.pc = 0x203d3a) :
    OtherCert K 3 x (fun y => (y.pc = if x.regs[12].setWidth 32 = 0 then 0x203e06 else 0x203d48) ∧ y.regs[7] = 4 ∧
      KeepsRegs [7] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ OpenGap.ip203d3a rfl unchanged rfl) with []
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203d3f rfl unchanged rfl) with [Direct.Form.test32X,Direct.PrepMap.test32X]
  all_goals try exact trivial
  refine AvoidCert.jcc32 (markOther _ _ OpenGap.ip203d42 rfl unchanged rfl) 0x203e06 0x203d48
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,by simp,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,zTest,BitVec.and_self,beq_iff_eq] <;> rfl
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep]

theorem fileAccess (pc : x.pc = 0x203de1) :
    OtherCert K 11 x (fun y => y.pc = 0x203e06 ∧ KeepsRegs [0,6,7] x.regs y.regs ∧
      y.regs[7].setWidth 32 &&& 7#32 = y.regs[7].setWidth 32 ∧ y.regs[7].setWidth 32 ≠ 0 ∧
      y.regs[7].setWidth 32 = request x.regs[3] x.regs[12] ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ OpenGap.ip203de1 rfl unchanged rfl) with [Direct.Form.xor32]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203de3 rfl unchanged rfl) with [Direct.Form.imm83,Direct.Form.immGroup,Direct.Form.ImmMode.code,Direct.Form.ImmMode.width,Direct.Form.ImmMode.word,Direct.Form.ImmMode.rm]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203de7 rfl unchanged rfl) with [Direct.PrepCert.Form.setByte,Direct.PrepParams.byteWrite]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203dea rfl unchanged rfl) with [Direct.Form.test32X,Direct.PrepMap.test32X]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203ded rfl unchanged rfl) with [Direct.Form.lea32,Direct.PrepMap.lea32]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203df4 rfl unchanged rfl) with []
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203df9 rfl unchanged rfl) with [Direct.Form.cmov32,Direct.PrepMap.cmov32]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203dfc rfl unchanged rfl) with [Direct.Form.move32]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203dfe rfl unchanged rfl) with [Direct.Form.shr32,Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,Direct.Form.shr_bits,Direct.Form.shr_zero_flags]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203e01 rfl unchanged rfl) with [Direct.Form.imm83,Direct.Form.immGroup,Direct.Form.ImmMode.code,Direct.Form.ImmMode.width,Direct.Form.ImmMode.word,Direct.Form.ImmMode.rm]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203e04 rfl unchanged rfl) with [Direct.PrepPci.or32]
  all_goals try exact trivial
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  rotate_left
  · simp [Direct.UserMap.and_value,leaSpec,mergeSet]
    split <;> (try split) <;> bv_kernel
  · simp [Direct.UserMap.and_value,leaSpec,mergeSet]
    split <;> (try split) <;> bv_kernel
  · have nz (af : Bool) (a b : BitVec 32) :
        condHolds 5#4 (testSpec af a b) = !(a &&& b == 0) := rfl
    simp [Direct.UserMap.and_value,leaSpec,mergeSet,nz,neCmp,request]

    generalize x.regs[3] = flags
    generalize x.regs[12] = acc
    bv_kernel
  intro j hj keep
  simp at keep
  simp only [Vector.getElem_set,eq_false (show (0:Nat) ≠ j by omega),eq_false (show (6:Nat) ≠ j by omega),eq_false (show (7:Nat) ≠ j by omega),↓reduceIte]

theorem createTest (pc : x.pc = 0x203d55) :
    OtherCert K 3 x (fun y => (y.pc = if x.regs[3].setWidth 8 &&& 0x40 = 0 then 0x203efe else 0x203d65) ∧
      y.regs[0] = 0xfffffffffffffffe ∧ KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  have bl (x : View) : Direct.Form.ImmMode.legacy.byte 0xc3 x = x.regs[3].setWidth 8 := rfl
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ OpenGap.ip203d55 rfl unchanged rfl) with []
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203d5c rfl unchanged rfl) with [Direct.Form.testF6,bl]
  all_goals try exact trivial
  refine AvoidCert.jcc32 (markOther _ _ OpenGap.ip203d5f rfl unchanged rfl) 0x203efe 0x203d65
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,by simp,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,zTest,beq_iff_eq] <;> rfl
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep]

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Effect
