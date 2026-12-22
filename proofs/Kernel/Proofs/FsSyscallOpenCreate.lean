import Kernel.Proofs.FsSyscallOpenExists
import Kernel.Proofs.FamilyPathsResolveBranch

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {K : Addr → Prop} {x : View} {d : Nat}

theorem absentCreatA (pc : x.pc = 0x203d55) :
    OtherCert K 3 x (fun y => (y.pc = 0x203efe ∨ y.pc = 0x203d65) ∧
      y.regs[0] = 0xfffffffffffffffe ∧ KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ OpenGap.ip203d55 rfl unchanged rfl) with []
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203d5c rfl unchanged rfl) with [Direct.Form.testF6]
  all_goals try exact trivial
  refine AvoidCert.jcc32 (markOther _ _ OpenGap.ip203d5f rfl unchanged rfl) 0x203efe 0x203d65
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,by simp,?_,rfl⟩
  · split <;> simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep]

theorem absentParentA (hd : d < 256) (pc : x.pc = 0x203d65) (bp : x.regs[5] = 0x123ff10)
    (dir : memLoad x.ram 0x123fee0 32 = BitVec.ofNat 32 d) :
    OtherCert K 4 x (fun y => (y.pc = 0x203efe ∨ y.pc = 0x203d7c) ∧
      y.regs[6] = BitVec.ofNat 64 (8296*d) ∧ KeepsRegs [6,7] x.regs y.regs ∧
      y.regs[7].setWidth 32 = BitVec.ofNat 32 d ∧ y.ram = x.ram) := by
  have word : memLoad x.ram 0x123fee0#64 32 = BitVec.ofNat 32 d := dir
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ OpenGap.ip203d65 rfl unchanged rfl) with [bp,word]
  · slot_guard [bp]
  slot_avoid_step (markOther _ _ OpenGap.ip203d68 rfl unchanged rfl) with [Open.Mode.scale hd,Direct.Form.mulImm32,Direct.Form.mul_value]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203d6f rfl unchanged rfl) with [KernelObjects.Ramfs.nlink_addr,Direct.Form.cmpMem32Imm8,ProcessRun.cmpDword]
  · (try rw [cx]); (try rw [si]); (try rw [uidEa]); (try rw [Open.Mode.modeEa]); (try rw [nlinkEa])
    exact ((FsRecovery.Inode.inode hd).sub 28 4 (by decide)).mono fun _ => Workspace.input
  refine AvoidCert.jcc32 (markOther _ _ OpenGap.ip203d76 rfl unchanged rfl) 0x203efe 0x203d7c
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,by simp,?_,by simp,rfl⟩
  · split <;> simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

set_option maxRecDepth 65536 in
theorem absentPermA (hd : d < 256) {p : Fin 16} (pc : x.pc = 0x203d7c)
    (si : x.regs[6] = BitVec.ofNat 64 (8296*d)) (proc : x.regs[14] = Direct.ProcessRun.entryAddr p) :
    OtherCert K 10 x (fun y => (y.pc = 0x203efe ∨ y.pc = 0x203dae) ∧
      y.regs[0] = 0xfffffffffffffff3 ∧ KeepsRegs [0,1,8] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ OpenGap.ip203d7c rfl unchanged rfl) with [proc,Direct.Form.load32X,Direct.Form.zeroLoad,View.ea]
  · first
      | exact ProcessRun.proc_input p (off := 700) (n := 4) (by decide)
      | slot_guard [proc]
  slot_avoid_step (markOther _ _ OpenGap.ip203d83 rfl unchanged rfl) with [si,KernelObjects.Ramfs.mode_addr]
  · (try rw [cx]); (try rw [si]); (try rw [uidEa]); (try rw [Open.Mode.modeEa]); (try rw [nlinkEa])
    exact ((FsRecovery.Inode.inode hd).sub 16 4 (by decide)).mono fun _ => Workspace.input
  slot_avoid_step (markOther _ _ OpenGap.ip203d89 rfl unchanged rfl) with [Direct.Form.move32X]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203d8c rfl unchanged rfl) with [Direct.Form.shr32X,Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,Direct.Form.shr_bits,Direct.Form.shr_zero_flags]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203d90 rfl unchanged rfl) with [si,Resolve.uidEa,Direct.UserMap.cmpMem32Reg,View.ea]
  · (try rw [cx]); (try rw [si]); (try rw [uidEa]); (try rw [Open.Mode.modeEa]); (try rw [nlinkEa])
    exact ((FsRecovery.Inode.inode hd).sub 20 4 (by decide)).mono fun _ => Workspace.input
  slot_avoid_step (markOther _ _ FamilySample.ip203d96 rfl unchanged rfl) with [Direct.PrepMap.cmov32X]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203d9a rfl unchanged rfl) with [Direct.Form.not32X]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203d9d rfl unchanged rfl) with []
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203da4 rfl unchanged rfl) with [Direct.Form.testF6]
  all_goals try exact trivial
  refine AvoidCert.jcc32 (markOther _ _ OpenGap.ip203da8 rfl unchanged rfl) 0x203efe 0x203dae
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,by simp,?_,rfl⟩
  · split <;> simp
  · intro j hj keep
    simp at keep
    simp only [Vector.getElem_set,eq_false (show (0:Nat) ≠ j by omega),eq_false (show (1:Nat) ≠ j by omega),eq_false (show (8:Nat) ≠ j by omega),↓reduceIte]

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
