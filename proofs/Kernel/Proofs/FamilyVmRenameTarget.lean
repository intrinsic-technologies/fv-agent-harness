import Kernel.Proofs.FamilyVmRenameAncestor

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.KernelObjects.Ramfs (inoMode)
open Paths.Remove (Kind)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {n : Ram} {x : View} {o t : Nat}

theorem absentTest (pc : x.pc = 0x204c2e) :
    Registry.PC.PhysicalJournal.Cert 2 x (fun y =>
      y.pc = (if x.regs[3].setWidth 32 = 0xffffffff then 0x204cd7 else 0x204c37) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204c2e rfl unchanged rfl) with []
  refine AvoidCert.jcc32 (markOther _ _ ip204c31 rfl unchanged rfl) 0x204cd7 0x204c37
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq]
  rfl

theorem oldDir (pc : x.pc = 0x204c37)
    (dx : x.regs[2].setWidth 32 = 0xf000 &&& inoMode n o) :
    Registry.PC.PhysicalJournal.Cert 2 x (fun y =>
      y.pc = (if Kind.wrong .rmdir n o then 0x204c6c else 0x204c3f) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204c37 rfl unchanged rfl) with [Direct.PrepMap.cmpImm32,dx]
  refine AvoidCert.jcc (markOther _ _ ip204c3d rfl unchanged rfl) 0x204c6c 0x204c3f
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,neq_branch]
  rfl

theorem newDir (pc : x.pc = 0x204c3f) (ht : t < 256)
    (bx : x.regs[3] = (BitVec.ofNat 32 t).setWidth 64) :
    Registry.PC.PhysicalJournal.Cert 6 x (fun y =>
      y.pc = (if Kind.wrong .rmdir x.ram t then 0x204b0e else 0x204c64) ∧
      y.regs[0] = 0xffffffffffffffec ∧ KeepsRegs [0,1] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204c3f rfl unchanged rfl) with [bx,Open.Mode.scale ht]
  jstep (markOther _ _ ip204c46 rfl unchanged rfl) with []
  jstep (markOther _ _ ip204c4b rfl unchanged rfl) with
    [Direct.EntryRestore.Nic.Wait.mask,Open.Mode.modeEa,Direct.UserMap.and_value]
  · exact ((FsRecovery.Inode.inode ht).sub 16 4 (by decide)).mono fun _ => Workspace.input
  jstep (markOther _ _ ip204c51 rfl unchanged rfl) with []
  jstep (markOther _ _ ip204c58 rfl unchanged rfl) with [Direct.PrepMap.cmpImm32]
  refine AvoidCert.jcc32 (markOther _ _ ip204c5e rfl unchanged rfl) 0x204b0e 0x204c64
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,by simp,?_,rfl⟩)
  · simp only [StatusFlags.ofRFLAGS_store,neq_branch]
    rfl
  · intro j hj free
    simp at free
    simp (disch := omega)

theorem oldDirAgain (pc : x.pc = 0x204c64)
    (dx : x.regs[2].setWidth 32 = 0xf000 &&& inoMode n o) :
    Registry.PC.PhysicalJournal.Cert 2 x (fun y =>
      y.pc = (if Kind.wrong .rmdir n o then 0x204c6c else 0x204c91) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204c64 rfl unchanged rfl) with [Direct.PrepMap.cmpImm32,dx]
  refine AvoidCert.jcc (markOther _ _ ip204c6a rfl unchanged rfl) 0x204c91 0x204c6c
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq,Kind.wrong]
  by_cases e : (0xf000 &&& inoMode n o) = 0x4000 <;> simp_all

theorem newFile (pc : x.pc = 0x204c6c) (ht : t < 256)
    (bx : x.regs[3] = (BitVec.ofNat 32 t).setWidth 64) :
    Registry.PC.PhysicalJournal.Cert 6 x (fun y =>
      y.pc = (if Kind.wrong .unlink x.ram t then 0x204b0e else 0x204c91) ∧
      y.regs[0] = 0xffffffffffffffeb ∧ KeepsRegs [0,1] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204c6c rfl unchanged rfl) with [bx,Open.Mode.scale ht]
  jstep (markOther _ _ ip204c73 rfl unchanged rfl) with []
  jstep (markOther _ _ ip204c78 rfl unchanged rfl) with
    [Direct.EntryRestore.Nic.Wait.mask,Open.Mode.modeEa,Direct.UserMap.and_value]
  · exact ((FsRecovery.Inode.inode ht).sub 16 4 (by decide)).mono fun _ => Workspace.input
  jstep (markOther _ _ ip204c7e rfl unchanged rfl) with []
  jstep (markOther _ _ ip204c85 rfl unchanged rfl) with [Direct.PrepMap.cmpImm32]
  refine AvoidCert.jcc32 (markOther _ _ ip204c8b rfl unchanged rfl) 0x204b0e 0x204c91
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,by simp,?_,rfl⟩)
  · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je]
    rfl
  · intro j hj free
    simp at free
    simp (disch := omega)

theorem targetDir (pc : x.pc = 0x204c91) (ht : t < 256)
    (bx : x.regs[3] = (BitVec.ofNat 32 t).setWidth 64) :
    Registry.PC.PhysicalJournal.Cert 5 x (fun y =>
      y.pc = (if Kind.wrong .rmdir x.ram t then 0x204cc4 else 0x204cac) ∧
      y.regs[12] = BitVec.ofNat 64 (8296*t) ∧ KeepsRegs [0,12] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204c91 rfl unchanged rfl) with [bx,Open.Mode.scale ht]
  jstep (markOther _ _ ip204c98 rfl unchanged rfl) with []
  jstep (markOther _ _ ip204c9d rfl unchanged rfl) with
    [FsRun.Open.maskX,Open.Mode.modeEa,Direct.UserMap.and_value]
  · exact ((FsRecovery.Inode.inode ht).sub 16 4 (by decide)).mono fun _ => Workspace.input
  jstep (markOther _ _ ip204ca5 rfl unchanged rfl) with [Direct.Form.cmp3D,Direct.PrepPci.cmpEax]
  refine AvoidCert.jcc (markOther _ _ ip204caa rfl unchanged rfl) 0x204cc4 0x204cac
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,by simp,?_,rfl⟩)
  · simp only [StatusFlags.ofRFLAGS_store,neq_branch]
    rfl
  · intro j hj free
    simp at free
    simp (disch := omega)

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename
