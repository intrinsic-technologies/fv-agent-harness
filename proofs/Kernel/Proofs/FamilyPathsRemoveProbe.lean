import Kernel.Proofs.FamilyPathsRemoveCursor

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inoId inoNlink inoParent)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Direct.LoaderBoundary (AvoidCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {i : Fin 16} {rs : Regs} {m : Ram} {x y : View} {j n : Nat}

theorem Cursor.same (h : Cursor i rs m j n x) (regs : y.regs = x.regs) (ram : y.ram = x.ram) :
    Cursor i rs m j n y := by
  refine ⟨⟨⟨?_,?_,?_,?_,ram.trans h.sel.ram⟩,?_,?_⟩,?_,?_⟩
  all_goals rw [regs]
  · exact h.sel.sp
  · exact h.sel.bp
  · exact h.sel.bx
  · exact h.sel.stride
  · exact h.sel.index
  · exact h.sel.offset
  · exact h.ptr
  · exact h.pos

theorem Cursor.idTest (h : Cursor i rs m j n x) (pc : x.pc = 0x2048b0) (hi : n < 256) :
    PhysicalJournal.Cert 2 x (fun y =>
      y.pc = (if inoId m n = 0 then 0x204890 else 0x2048b7) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  have id : x.regs[0] + 0xffffffffffffffe4#64 = inodeAddr n := by
    rw [h.ptr,BitVec.add_assoc]
    exact BitVec.add_zero _
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip2048b0 rfl unchanged rfl) with [id]
  · simpa using ((FsRecovery.Inode.inode hi).sub 0 8 (by decide)).mono fun _ => Workspace.input
  refine AvoidCert.jcc (markOther _ _ ip2048b5 rfl unchanged rfl) 0x204890 0x2048b7
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq,h.sel.ram]
  rfl

theorem Cursor.linkTest (h : Cursor i rs m j n x) (pc : x.pc = 0x2048b7) (hi : n < 256) :
    PhysicalJournal.Cert 2 x (fun y =>
      y.pc = (if inoNlink m n = 0 then 0x204890 else 0x2048bc) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip2048b7 rfl unchanged rfl) with
    [Direct.Form.cmpMem32Imm8,Direct.ProcessRun.cmpDword,h.ptr]
  · exact ((FsRecovery.Inode.inode hi).sub 28 4 (by decide)).mono fun _ => Workspace.input
  refine AvoidCert.jcc (markOther _ _ ip2048ba rfl unchanged rfl) 0x204890 0x2048bc
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq,h.sel.ram]
  rfl

theorem Cursor.parentTest (h : Cursor i rs m j n x) (pc : x.pc = 0x2048bc) (hi : n < 256) :
    PhysicalJournal.Cert 2 x (fun y =>
      y.pc = (if inoParent m n = BitVec.ofNat 32 j then 0x2048c1 else 0x204890) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  have par : x.regs[0] + 0xfffffffffffffffc#64 = inodeAddr n + 24#64 := by
    rw [h.ptr,BitVec.add_assoc]
    rfl
  have idx : x.regs[7] = (BitVec.ofNat 32 j).setWidth 64 := h.sel.index
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip2048bc rfl unchanged rfl) with
    [Direct.Form.cmpMem32Reg,Direct.UserMap.cmpMem32Reg,par,idx,KernelObjects.Ramfs.zext32_low]
  · exact ((FsRecovery.Inode.inode hi).sub 24 4 (by decide)).mono fun _ => Workspace.input
  refine AvoidCert.jcc (markOther _ _ ip2048bf rfl unchanged rfl) 0x204890 0x2048c1
    (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,neq_branch,Bool.not_eq_true',beq_eq_false_iff_ne,
    ite_not,h.sel.ram]
  rfl

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
