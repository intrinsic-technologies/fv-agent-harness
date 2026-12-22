import Kernel.Proofs.WordCompareOpenMode
import Kernel.Proofs.AssemblyDriverCheckedAvoid
import Kernel.Proofs.FsSyscallOpenGapSites
import Kernel.Proofs.NetRunPhase

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {K : Addr → Prop} {x : View} {i : Nat}

theorem uidEa (i : Nat) :
    BitVec.ofNat 64 (8296*i) + 0x222af4#64 = KernelObjects.Ramfs.inodeAddr i + 20#64 :=
  KernelObjects.Ramfs.uid_addr i

theorem nlinkEa (i : Nat) :
    BitVec.ofNat 64 (8296*i) + 0x222afc#64 = KernelObjects.Ramfs.inodeAddr i + 28#64 :=
  KernelObjects.Ramfs.nlink_addr i

theorem existsExclA (pc : x.pc = 0x203cf3) :
    OtherCert K 5 x (fun y => (y.pc = 0x203efe ∨ y.pc = 0x203d08) ∧
      y.regs[0] = 0xffffffffffffffef ∧ KeepsRegs [0,6] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ OpenGap.ip203cf3 rfl unchanged rfl) with [Direct.Form.move32]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203cf5 rfl unchanged rfl) with [Direct.Form.not32,Direct.PrepMap.not32]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203cf7 rfl unchanged rfl) with []
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203cfe rfl unchanged rfl) with [Direct.Form.testF6]
  all_goals try exact trivial
  refine AvoidCert.jcc32 (markOther _ _ OpenGap.ip203d02 rfl unchanged rfl) 0x203efe 0x203d08
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,by simp,?_,rfl⟩
  · split <;> simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

theorem existsKindA (hi : i < 256) (pc : x.pc = 0x203d08)
    (cx : x.regs[1] = (BitVec.ofNat 32 i).setWidth 64) :
    OtherCert K 5 x (fun y => (y.pc = 0x203de1 ∨ y.pc = 0x203d25) ∧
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
  · split <;> simp
  · intro j hj keep
    simp at keep
    simp only [Vector.getElem_set,eq_false (show (0:Nat) ≠ j by omega),eq_false (show (1:Nat) ≠ j by omega),↓reduceIte]

theorem dirTruncA (pc : x.pc = 0x203d25) :
    OtherCert K 4 x (fun y => (y.pc = 0x203e30 ∨ y.pc = 0x203d3a) ∧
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
  · split <;> simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

theorem dirModeA (pc : x.pc = 0x203d3a) :
    OtherCert K 3 x (fun y => (y.pc = 0x203e06 ∨ y.pc = 0x203d48) ∧ y.regs[7] = 4 ∧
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
  · split <;> simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep]

theorem dirJumpA (pc : x.pc = 0x203d48) :
    OtherCert K 1 x (fun y => y.pc = 0x203e30 ∧ y.regs = x.regs ∧ y.ram = x.ram) :=
  AvoidCert.jump (markOther _ _ OpenGap.ip203d48 rfl unchanged rfl) 0x203e30 (by decide +kernel)
    (by decide) pc (.done ⟨rfl,rfl,rfl⟩)

theorem mergeSet (c : Bool) : mergeGPR 8 (setccSpec c) 0#64 = if c then 1#64 else 0#64 := by
  cases c <;> decide

theorem fileModeA (pc : x.pc = 0x203de1) :
    OtherCert K 11 x (fun y => y.pc = 0x203e06 ∧ KeepsRegs [0,6,7] x.regs y.regs ∧
      y.regs[7].setWidth 32 &&& 7#32 = y.regs[7].setWidth 32 ∧ y.regs[7].setWidth 32 ≠ 0 ∧
      y.ram = x.ram) := by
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
  refine ⟨rfl,?_,?_,?_,rfl⟩
  rotate_left
  · simp [Direct.UserMap.and_value,leaSpec,mergeSet]
    split <;> (try split) <;> bv_kernel
  · simp [Direct.UserMap.and_value,leaSpec,mergeSet]
    split <;> (try split) <;> bv_kernel
  intro j hj keep
  simp at keep
  simp only [Vector.getElem_set,eq_false (show (0:Nat) ≠ j by omega),eq_false (show (6:Nat) ≠ j by omega),eq_false (show (7:Nat) ≠ j by omega),↓reduceIte]

theorem grantOf {af : Bool} {want sel : BitVec 32} {hi : BitVec 64}
    (h : ¬ (mergeGPR 8 (setccSpec (condHolds 4#4 (testSpec af want (notSpec sel)))) hi).setWidth 8 = 0) :
    want &&& ~~~sel = 0 := by
  rw [Direct.PrepParams.low_byte] at h
  refine Classical.byContradiction fun hne => h ?_
  have c : condHolds 4#4 (testSpec af want (notSpec sel)) = false := by
    change (want &&& notSpec sel == 0) = false
    simpa [notSpec] using hne
  rw [c]
  rfl

theorem grantBridge {mode iuid uid want : BitVec 32} (small : want &&& 7#32 = want)
    (z : want &&& ~~~(if condHolds 5#4 (cmpSpec iuid uid) = true then mode
      else (mode.setWidth 64 >>> 6).setWidth 32) = 0) :
    (cmpSpec ((if (!(cmpSpec iuid uid).ZF) = true then mode else mode >>> 6) &&& want &&& 7)
      want).ZF = true := by
  have hc : condHolds 5#4 (cmpSpec iuid uid) = !(cmpSpec iuid uid).ZF := rfl
  have hs : (mode.setWidth 64 >>> 6).setWidth 32 = mode >>> 6 := by bv_kernel
  rw [hc,hs] at z
  generalize (if (!(cmpSpec iuid uid).ZF) = true then mode else mode >>> 6) = sel at z ⊢
  simp only [cmpSpec_ZF,beq_iff_eq]
  bv_kernel

set_option maxRecDepth 65536 in
theorem permA (hi : i < 256) {p : Fin 16} (pc : x.pc = 0x203e06)
    (cx : x.regs[1] = BitVec.ofNat 64 (8296*i)) (proc : x.regs[14] = Direct.ProcessRun.entryAddr p)
    (small : x.regs[7].setWidth 32 &&& 7#32 = x.regs[7].setWidth 32) :
    OtherCert K 10 x (fun y => y.pc = 0x203e30 ∧ y.regs[0] = 0xfffffffffffffff3 ∧
      KeepsRegs [0,1,6] x.regs y.regs ∧
      (y.regs[6].setWidth 8 ≠ 0 → KernelObjects.Ramfs.PermOk (KernelObjects.Ramfs.inoMode x.ram i)
        (KernelObjects.Ramfs.inoUid x.ram i) (memLoad x.ram (Direct.ProcessRun.entryAddr p + 700) 32)
        (x.regs[7].setWidth 32)) ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ OpenGap.ip203e06 rfl unchanged rfl) with [cx,KernelObjects.Ramfs.uid_addr]
  · (try rw [cx]); (try rw [si]); (try rw [uidEa]); (try rw [Open.Mode.modeEa]); (try rw [nlinkEa])
    exact ((FsRecovery.Inode.inode hi).sub 20 4 (by decide)).mono fun _ => Workspace.input
  slot_avoid_step (markOther _ _ OpenGap.ip203e0c rfl unchanged rfl) with [cx,KernelObjects.Ramfs.mode_addr]
  · (try rw [cx]); (try rw [si]); (try rw [uidEa]); (try rw [Open.Mode.modeEa]); (try rw [nlinkEa])
    exact ((FsRecovery.Inode.inode hi).sub 16 4 (by decide)).mono fun _ => Workspace.input
  slot_avoid_step (markOther _ _ OpenGap.ip203e12 rfl unchanged rfl) with [Direct.Form.move32]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203e14 rfl unchanged rfl) with [Direct.Form.shr32,Direct.Form.ShiftKind.fixed,Direct.Form.ShiftKind.result,Direct.Form.shr_bits,Direct.Form.shr_zero_flags]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ DwordCompare.ip203e17 rfl unchanged rfl) with [proc,Direct.DwordCompare.regMemX,Direct.DwordCompare.loadFlags]
  · first
      | exact ProcessRun.proc_input p (off := 700) (n := 4) (by decide)
      | slot_guard [proc]
  slot_avoid_step (markOther _ _ OpenGap.ip203e1e rfl unchanged rfl) with [Direct.Form.cmov32,Direct.PrepMap.cmov32]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203e21 rfl unchanged rfl) with [Direct.Form.not32,Direct.PrepMap.not32]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203e23 rfl unchanged rfl) with [Direct.Form.test32,Direct.PrepMap.test32]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203e25 rfl unchanged rfl) with [Direct.PrepCert.Form.setByteX,Direct.PrepParams.byteWrite]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203e29 rfl unchanged rfl) with []
  all_goals try exact trivial
  apply AvoidCert.done
  refine ⟨rfl,by simp,?_,?_,rfl⟩
  rotate_left
  · intro h
    simp at h
    apply (KernelObjects.Ramfs.permOk_iff _ _ _ _).mp
    have z := grantOf h
    rw [uidEa,Open.Mode.modeEa] at z
    exact grantBridge small z
  intro j hj keep
  simp at keep
  simp only [Vector.getElem_set,eq_false (show (0:Nat) ≠ j by omega),eq_false (show (1:Nat) ≠ j by omega),eq_false (show (6:Nat) ≠ j by omega),↓reduceIte]

theorem verdictA (pc : x.pc = 0x203e30) :
    OtherCert K 3 x (fun y => (y.pc = 0x203efe ∨ y.pc = 0x203e3c) ∧
      (y.pc = 0x203e3c → x.regs[6].setWidth 8 ≠ 0) ∧ y.regs[13] = 0 ∧
      KeepsRegs [13] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ OpenGap.ip203e30 rfl unchanged rfl) with [Direct.Form.xor32X]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ OpenGap.ip203e33 rfl unchanged rfl) with [Direct.Form.test8X,Direct.PrepCert.Form.testBytesX]
  all_goals try exact trivial
  refine AvoidCert.jcc32 (markOther _ _ OpenGap.ip203e36 rfl unchanged rfl) 0x203efe 0x203e3c
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,?_,by simp,?_,rfl⟩
  · split <;> simp
  · split
    · intro h
      simp at h
    · rename_i hc
      intro _ hz
      apply hc
      simp [StatusFlags.ofRFLAGS_store,hz]
      rfl
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep]

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
