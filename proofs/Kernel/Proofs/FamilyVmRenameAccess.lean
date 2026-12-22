import Kernel.Proofs.FamilyVmRenameChecks

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs entryAddr fieldAddr)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.KernelObjects.Ramfs (inoMode inoUid inoNlink)
open Paths (callerUid mkdirDeniedBranch linkEa)
open Paths.Remove (deniedMask)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {i : Fin 16} {rs : Regs} {n : Ram} {x : View} {d : Nat}

theorem r8Byte (x : View) : (Direct.Form.ImmMode.rex 0x41).byte 0xc0 x = x.regs[8].setWidth 8 := rfl

theorem newAccess (pc : x.pc = 0x204b8d) (h : Here rs n x)
    (uid : x.regs[2] = (callerUid i n).setWidth 64)
    (hd : d < 256) (word : memLoad n 0x123fee8#64 32 = BitVec.ofNat 32 d) :
    Registry.PC.PhysicalJournal.Cert 8 x (fun y => y.pc = 0x204bb2 ∧
      y.regs[8].setWidth 8 = deniedMask i n d ∧ y.regs[6] = BitVec.ofNat 64 (8296*d) ∧
      y.regs[14] = (BitVec.ofNat 32 d).setWidth 64 ∧ y.regs[0] = x.regs[0] ∧
      y.regs[1] = x.regs[1] ∧ y.regs[3] = x.regs[3] ∧ Here rs n y) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204b8d rfl unchanged rfl) with
    [Direct.Form.load32X,Direct.Form.zeroLoad,h.bp,h.ram,word]
  · slot_guard [h.bp]
  jstep (markOther _ _ ip204b91 rfl unchanged rfl) with [Open.Mode.scale hd]
  jstep (markOther _ _ ip204b98 rfl unchanged rfl) with [Open.Mode.modeEa]
  · exact ((FsRecovery.Inode.inode hd).sub 16 4 (by decide)).mono fun _ => Workspace.input
  jstep (markOther _ _ ip204b9e rfl unchanged rfl) with [Direct.Form.move32X]
  jstep (markOther _ _ ip204ba1 rfl unchanged rfl) with [Direct.UserAlloc.shr32X,Direct.UserAlloc.shr32_value]
  jstep (markOther _ _ ip204ba5 rfl unchanged rfl) with
    [Direct.Form.cmpMem32Reg,Direct.UserMap.cmpMem32Reg,Resolve.uidEa]
  · exact ((FsRecovery.Inode.inode hd).sub 20 4 (by decide)).mono fun _ => Workspace.input
  jstep (markOther _ _ ip204bab rfl unchanged rfl) with [Direct.PrepMap.cmov32X]
  jstep (markOther _ _ ip204baf rfl unchanged rfl) with [Direct.UserCopy.not32X]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,⟨?_,?_,?_,?_,rfl⟩⟩
  · have ne (a b : BitVec 32) : condHolds (5#4) (cmpSpec a b) = !(a == b) := neq_branch a b
    simp [deniedMask,Resolve.searchBits,inoUid,inoMode,callerUid,fieldAddr,ne,uid]
    rfl
  all_goals simp [h.sp,h.bp,h.r12,h.r15]

theorem newCheck (pc : x.pc = 0x204bb2) (bits : x.regs[8].setWidth 8 = deniedMask i n d) :
    Registry.PC.PhysicalJournal.Cert 2 x (fun y =>
      y.pc = (if deniedMask i n d &&& 3 = 0 then 0x204bbc else 0x204b0e) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204bb2 rfl unchanged rfl) with [Direct.Form.testF6,r8Byte,bits]
  refine AvoidCert.jcc32 (markOther _ _ ip204bb6 rfl unchanged rfl) 0x204b0e 0x204bbc
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,mkdirDeniedBranch,Bool.not_eq_true',beq_eq_false_iff_ne,ite_not]
  rfl

theorem newLink (pc : x.pc = 0x204bbc) (h : Here rs n x) (hd : d < 256)
    (off : x.regs[6] = BitVec.ofNat 64 (8296*d)) :
    Registry.PC.PhysicalJournal.Cert 3 x (fun y =>
      y.pc = (if inoNlink n d = 0 then 0x204b0e else 0x204bd0) ∧
      y.regs[0] = 0xfffffffffffffffe ∧ KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204bbc rfl unchanged rfl) with
    [Direct.Form.cmpMem32Imm8,Direct.ProcessRun.cmpDword,off,linkEa]
  · exact ((FsRecovery.Inode.inode hd).sub 28 4 (by decide)).mono fun _ => Workspace.input
  jstep (markOther _ _ ip204bc3 rfl unchanged rfl) with []
  refine AvoidCert.jcc32 (markOther _ _ ip204bca rfl unchanged rfl) 0x204b0e 0x204bd0
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,by simp,?_,rfl⟩)
  · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq,h.ram]
    rfl
  · intro j hj free
    have ne : 0 ≠ j := fun e => free (by simp [e])
    simp [ne]

theorem sameTest (pc : x.pc = 0x204bd0) (bp : x.regs[5] = 0x123ff10) :
    Registry.PC.PhysicalJournal.Cert 3 x (fun y =>
      y.pc = (if (x.regs[1].setWidth 32 = memLoad x.ram 0x123feec 32)
        then 0x204d0c else 0x204bdb) ∧
      y.regs[3] = (memLoad x.ram 0x123feec 32).setWidth 64 ∧
      KeepsRegs [3] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204bd0 rfl unchanged rfl) with [bp]
  · slot_guard [bp]
  jstep (markOther _ _ ip204bd3 rfl unchanged rfl) with [Direct.PrepMap.cmpReg32]
  refine AvoidCert.jcc32 (markOther _ _ ip204bd5 rfl unchanged rfl) 0x204d0c 0x204bdb
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,by simp,?_,rfl⟩)
  · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq]
    rfl
  · intro j hj free
    simp at free
    simp (disch := omega)

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename
