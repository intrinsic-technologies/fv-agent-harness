import Kernel.Proofs.FamilyPathsUnlinkFree
import Kernel.Proofs.FamilyPathsRemoveGuard

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Unlink
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inoId inoRefs)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Direct.LoaderBoundary (AvoidCert)
open Direct.FsRecovery.Inode (id_ea refs_ea)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {i : Fin 16} {j : Nat} {x : View} {m : Ram} {rs : Regs}

theorem index (pc : x.pc = 0x204a0d) (lo : 4 ≤ j) (hi : j < 256)
    (idx : x.regs[1] = (BitVec.ofNat 32 j).setWidth 64) :
    PhysicalJournal.Cert 2 x (fun y =>
      y.pc = 0x204a16 ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204a0d rfl unchanged rfl) with []
  refine AvoidCert.jcc32 (markOther _ _ ip204a10 rfl unchanged rfl) 0x204a9d 0x204a16
    (by decide) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.test_je,beq_iff_eq,idx,rootEq hi,
    ite_eq_right (show j ≠ 0 by omega)]
  rfl

theorem locate (h : Selected .unlink i rs m j x) (pc : x.pc = 0x204a0d)
    (lo : 4 ≤ j) (hi : j < 256) :
    PhysicalJournal.Cert (2+3) x (fun y =>
      y.pc = (if inoId m j = 0 then 0x204a9d else 0x204a23) ∧ Located rs m j y) := by
  refine (index pc lo hi h.index).bind (m := 3) ?_
  rintro y ⟨rip,regs,ram⟩
  have base : y.regs[2] = BitVec.ofNat 64 (8296*j) := by rw [regs]; exact h.offset
  apply AvoidCert.atPc rip
  jstep (markOther _ _ ip204a16 rfl unchanged rfl) with [base,id_ea]
  jstep (markOther _ _ ip204a1d rfl unchanged rfl) with []
  · exact (FsRecovery.Inode.first hi).mono fun _ => Workspace.input
  refine AvoidCert.jcc (markOther _ _ ip204a21 rfl unchanged rfl) 0x204a9d 0x204a23
    (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,?_,?_,?_,ram.trans h.ram⟩
  · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq,ram,h.ram]
    rfl
  · simp [regs,h.sp]
  · simp [regs,h.stride]
  · simp [base]
  · simp

theorem Located.refs (h : Located rs m j x) (pc : x.pc = 0x204a23) (hi : j < 256) :
    PhysicalJournal.Cert 2 x (fun y =>
      y.pc = (if inoRefs m j = 0 then 0x204a2c else 0x204a9d) ∧ Located rs m j y) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204a23 rfl unchanged rfl) with
    [Direct.Form.cmpMem32Imm8,Direct.ProcessRun.cmpDword,h.base,refs_ea]
  · exact ((inodeArea hi).sub 32 4 (by decide)).mono fun _ => Workspace.input
  refine AvoidCert.jcc (markOther _ _ ip204a2a rfl unchanged rfl) 0x204a9d 0x204a2c
    (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,h.sp,h.stride,h.base,h.ptr,h.ram⟩
  simp only [StatusFlags.ofRFLAGS_store,neq_branch,Bool.not_eq_true',beq_eq_false_iff_ne,
    ite_not,h.ram]
  rfl

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.Unlink
