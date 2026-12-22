import Kernel.Proofs.FamilyVmRenameOld
import Kernel.Proofs.FamilyPathsRemovePermission

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs entryAddr fieldAddr)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.KernelObjects.Ramfs (inoMode inoUid)
open Paths (callerUid mkdirDeniedBranch)
open Paths.Remove (deniedMask dilByte)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {i : Fin 16} {rs : Regs} {n : Ram} {x : View} {d : Nat}

structure Here (rs : Regs) (n : Ram) (y : View) : Prop where
  sp : y.regs[4] = 0x123fee0
  bp : y.regs[5] = 0x123ff10
  r12 : y.regs[12] = rs[12]
  r15 : y.regs[15] = rs[15]
  ram : y.ram = n

theorem newTest (pc : x.pc = 0x204b09) :
    Registry.PC.PhysicalJournal.Cert 2 x (fun y =>
      y.pc = (if x.regs[0] = 0 then 0x204b23 else 0x204b0e) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204b09 rfl unchanged rfl) with []
  refine AvoidCert.jcc (markOther _ _ ip204b0c rfl unchanged rfl) 0x204b23 0x204b0e
    (by decide) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.test_je,beq_iff_eq]
  rfl

theorem missing (pc : x.pc = 0x204b23) (bp : x.regs[5] = 0x123ff10) :
    Registry.PC.PhysicalJournal.Cert 5 x (fun y =>
      y.pc = (if (memLoad x.ram 0x123fee4 32).setWidth 64 = 0xffffffff
        then 0x204b0e else 0x204b37) ∧
      y.regs[0] = 0xfffffffffffffffe ∧ y.regs[1] = (memLoad x.ram 0x123fee4 32).setWidth 64 ∧
      KeepsRegs [0,1,2] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204b23 rfl unchanged rfl) with [bp]
  · slot_guard [bp]
  jstep (markOther _ _ ip204b26 rfl unchanged rfl) with []
  jstep (markOther _ _ ip204b2b rfl unchanged rfl) with []
  jstep (markOther _ _ ip204b32 rfl unchanged rfl) with []
  refine AvoidCert.jcc (markOther _ _ ip204b35 rfl unchanged rfl) 0x204b0e 0x204b37
    (by decide) rfl (by decide) rfl (.done ⟨?_,by simp,by simp,?_,rfl⟩)
  · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq]
    rfl
  · intro j hj free
    simp at free
    simp (disch := omega)

theorem root (pc : x.pc = 0x204b37) :
    Registry.PC.PhysicalJournal.Cert 2 x (fun y =>
      y.pc = (if x.regs[1] = 0 then 0x204bfb else 0x204b40) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204b37 rfl unchanged rfl) with []
  refine AvoidCert.jcc32 (markOther _ _ ip204b3a rfl unchanged rfl) 0x204bfb 0x204b40
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.test_je,beq_iff_eq]
  rfl

theorem nameOld (pc : x.pc = 0x204b40) :
    Registry.PC.PhysicalJournal.Cert 2 x (fun y =>
      y.pc = (if memLoad x.ram 0x629400 8 = 0 then 0x204bfb else 0x204b4d) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  refine PathsReplay.Direct.SlotModel.FsRun.Paths.cmpRipZero (markOther _ _ ip204b40 rfl unchanged rfl) pc (next := 0x204b47)
    (addr := 0x629400) rfl (by decide +kernel) ?_ ?_
  · exact ⟨by decide,by decide,fun p lo hi => Workspace.input (.inl (by
      simp only [BitVec.reduceToNat] at lo hi
      omega))⟩
  refine AvoidCert.jcc32 (markOther _ _ ip204b47 rfl unchanged rfl) 0x204bfb 0x204b4d
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq]

theorem nameNew (pc : x.pc = 0x204b4d) :
    Registry.PC.PhysicalJournal.Cert 2 x (fun y =>
      y.pc = (if memLoad x.ram 0x629540 8 = 0 then 0x204bfb else 0x204b5a) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  refine PathsReplay.Direct.SlotModel.FsRun.Paths.cmpRipZero (markOther _ _ ip204b4d rfl unchanged rfl) pc (next := 0x204b54)
    (addr := 0x629540) rfl (by decide +kernel) ?_ ?_
  · exact ⟨by decide,by decide,fun p lo hi => Workspace.input (.inl (by
      simp only [BitVec.reduceToNat] at lo hi
      omega))⟩
  refine AvoidCert.jcc32 (markOther _ _ ip204b54 rfl unchanged rfl) 0x204bfb 0x204b5a
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq]

theorem invalid (pc : x.pc = 0x204bfb) :
    Registry.PC.PhysicalJournal.Cert 2 x (fun y => y.pc = 0x204b0e ∧
      y.regs[0] = 0xffffffffffffffea ∧ KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204bfb rfl unchanged rfl) with []
  refine AvoidCert.jump (markOther _ _ ip204c02 rfl unchanged rfl) 0x204b0e
    (by decide +kernel) (by decide) rfl (.done ⟨rfl,by simp,?_,rfl⟩)
  intro j hj free
  have ne : 0 ≠ j := fun e => free (by simp [e])
  simp [ne]

theorem same (pc : x.pc = 0x204d0c) :
    Registry.PC.PhysicalJournal.Cert 2 x (fun y => y.pc = 0x204b0e ∧
      y.regs[0] = 0 ∧ KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204d0c rfl unchanged rfl) with []
  refine AvoidCert.jump (markOther _ _ ip204d0e rfl unchanged rfl) 0x204b0e
    (by decide +kernel) (by decide) rfl (.done ⟨rfl,by simp,?_,rfl⟩)
  intro j hj free
  have ne : 0 ≠ j := fun e => free (by simp [e])
  simp [ne]

theorem oldAccess (pc : x.pc = 0x204b5a) (h : Here rs n x) (bx : x.regs[3] = entryAddr i)
    (hd : d < 256) (word : memLoad n 0x123fee0#64 32 = BitVec.ofNat 32 d) :
    Registry.PC.PhysicalJournal.Cert 10 x (fun y => y.pc = 0x204b87 ∧
      y.regs[7].setWidth 8 = deniedMask i n d ∧ y.regs[0] = 0xfffffffffffffff3 ∧
      y.regs[2] = (callerUid i n).setWidth 64 ∧ y.regs[1] = x.regs[1] ∧
      y.regs[14] = x.regs[14] ∧ y.regs[3] = x.regs[3] ∧ Here rs n y) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204b5a rfl unchanged rfl) with [h.bp,h.ram,word]
  · slot_guard [h.bp]
  jstep (markOther _ _ ip204b5d rfl unchanged rfl) with [bx,h.ram]
  · exact ProcessRun.proc_input i (off := 700) (n := 4) (by decide)
  jstep (markOther _ _ ip204b63 rfl unchanged rfl) with [Open.Mode.scale hd]
  jstep (markOther _ _ ip204b6a rfl unchanged rfl) with [Open.Mode.modeEa]
  · exact ((FsRecovery.Inode.inode hd).sub 16 4 (by decide)).mono fun _ => Workspace.input
  jstep (markOther _ _ ip204b70 rfl unchanged rfl) with []
  jstep (markOther _ _ ip204b72 rfl unchanged rfl) with [Direct.Form.shr32,Direct.Form.ShiftKind.fixed,
    Direct.Form.ShiftKind.result,Direct.Form.shr_bits,Direct.Form.shr_zero_flags]
  jstep (markOther _ _ ip204b75 rfl unchanged rfl) with
    [Direct.Form.cmpMem32Reg,Direct.UserMap.cmpMem32Reg,Resolve.uidEa]
  · exact ((FsRecovery.Inode.inode hd).sub 20 4 (by decide)).mono fun _ => Workspace.input
  jstep (markOther _ _ ip204b7b rfl unchanged rfl) with [Direct.PrepMap.cmov32]
  jstep (markOther _ _ ip204b7e rfl unchanged rfl) with [Direct.Form.not32,Direct.PrepMap.not32]
  jstep (markOther _ _ ip204b80 rfl unchanged rfl) with []
  apply AvoidCert.done
  refine ⟨rfl,?_,by simp,?_,?_,?_,?_,⟨?_,?_,?_,?_,rfl⟩⟩
  · have ne (a b : BitVec 32) : condHolds (5#4) (cmpSpec a b) = !(a == b) := neq_branch a b
    simp [deniedMask,Resolve.searchBits,inoUid,inoMode,callerUid,fieldAddr,ne]
    rfl
  · simp [callerUid,fieldAddr]
  all_goals simp [h.sp,h.bp,h.r12,h.r15,bx]

theorem oldCheck (pc : x.pc = 0x204b87) (bits : x.regs[7].setWidth 8 = deniedMask i n d) :
    Registry.PC.PhysicalJournal.Cert 2 x (fun y =>
      y.pc = (if deniedMask i n d &&& 3 = 0 then 0x204b8d else 0x204b0e) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204b87 rfl unchanged rfl) with [Direct.Form.testF6,dilByte,bits]
  refine AvoidCert.jcc (markOther _ _ ip204b8b rfl unchanged rfl) 0x204b0e 0x204b8d
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,mkdirDeniedBranch,Bool.not_eq_true',beq_eq_false_iff_ne,ite_not]
  rfl

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename
