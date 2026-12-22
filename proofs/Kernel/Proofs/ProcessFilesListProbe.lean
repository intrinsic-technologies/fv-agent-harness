import Kernel.Proofs.ProcessFilesListSurvey

namespace Kernel.Proofs.Direct.ProcessFiles.Listing
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inoId inoNlink inoParent)
open SlotModel.FsRun.FamilyFiles
open SlotModel.SysTransition.History (sameMx)
open SlotModel.SysTransition.Driver.Framed.FilePC (stamp)
open ProcessView.Files (Candidate Inode generation)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option pp.structureInstances false

variable {i j : Nat} {x y z : View} {m : Ram} {dir u : Inode}

structure Loaded (j i : Nat) (x y : View) : Prop where
  cursor : DentsCursor j i y
  saved : Saved x y
  old : y.regs[15] = x.regs[15]
  value : y.regs[2] = inoId x.ram i

theorem loadCandidate (h : DentsCursor j i x) (pc : x.pc = 0x20449a) (hi : i < 256) :
    SlotModel.SysTransition.Driver.Framed.FilePC.Proof 3 x (fun y => Loaded j i x y ∧
      y.pc = if inoId x.ram i = 0 then 0x204490 else 0x2044a6) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip20449a rfl sameMx rfl) with [h.ax,dentsId]
  · exact (SlotModel.FsRecovery.Inode.first hi).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (stamp _ _ ip2044a1 rfl sameMx rfl) with []
  refine AvoidCert.jcc (stamp _ _ ip2044a4 rfl sameMx rfl) 0x204490 0x2044a6
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.count,by simpa using h.ax,
    by simpa using h.cx,by simpa using h.best⟩,⟨rfl,by simp,by simp⟩,by simp,?_⟩,?_⟩
  · simp [inoId]
  · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.test_je,beq_iff_eq]
    <;> rfl

theorem Loaded.same (h : Loaded j i x y) (regs : z.regs = y.regs) (ram : z.ram = y.ram) :
    Loaded j i x z := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,⟨ram.trans h.saved.ram,?_,?_⟩,?_,?_⟩
  all_goals rw [regs]
  · exact h.cursor.sp
  · exact h.cursor.bp
  · exact h.cursor.count
  · exact h.cursor.ax
  · exact h.cursor.cx
  · exact h.cursor.best
  · exact h.saved.dir
  · exact h.saved.pos
  · exact h.old
  · exact h.value

theorem Loaded.links (h : Loaded j i x y) (pc : y.pc = 0x2044a6) (hi : i < 256) :
    SlotModel.SysTransition.Driver.Framed.FilePC.Proof 2 y (fun z => Loaded j i x z ∧
      z.pc = if inoNlink x.ram i = 0 then 0x204490 else 0x2044af) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip2044a6 rfl sameMx rfl) with
    [Direct.ProcessRun.cmpDword,h.cursor.ax,dentsLinks]
  · exact ((SlotModel.FsRecovery.Inode.inode hi).sub 28 4 (by decide)).mono fun _ => SlotModel.Workspace.input
  refine AvoidCert.jcc (stamp _ _ ip2044ad rfl sameMx rfl) 0x204490 0x2044af
    (by decide +kernel) rfl (by decide) rfl (.done ⟨h.same rfl rfl,?_⟩)
  simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq,h.saved.ram]
  <;> rfl

theorem Loaded.parent (h : Loaded j i x y) (pc : y.pc = 0x2044af) (hi : i < 256) :
    SlotModel.SysTransition.Driver.Framed.FilePC.Proof 2 y (fun z => Loaded j i x z ∧
      z.pc = if inoParent x.ram i = x.regs[14].setWidth 32 then 0x2044b8 else 0x204490) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip2044af rfl sameMx rfl) with
    [Direct.DwordCompare.memRegX,Direct.DwordCompare.loadFlags,h.cursor.ax,dentsParent]
  · exact ((SlotModel.FsRecovery.Inode.inode hi).sub 24 4 (by decide)).mono fun _ => SlotModel.Workspace.input
  refine AvoidCert.jcc (stamp _ _ ip2044b6 rfl sameMx rfl) 0x204490 0x2044b8
    (by decide +kernel) rfl (by decide) rfl (.done ⟨h.same rfl rfl,?_⟩)
  simp only [StatusFlags.ofRFLAGS_store,neq_branch,Bool.not_eq_true',beq_eq_false_iff_ne,
    ite_not,h.saved.ram,h.saved.dir]
  <;> rfl

theorem Loaded.offset (h : Loaded j i x y) (pc : y.pc = 0x2044b8) :
    SlotModel.SysTransition.Driver.Framed.FilePC.Proof 2 y (fun z => Loaded j i x z ∧
      z.pc = if (inoId x.ram i).toNat ≤ x.regs[12].toNat then 0x204490 else 0x2044bd) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip2044b8 rfl sameMx rfl) with []
  refine AvoidCert.jcc (stamp _ _ ip2044bb rfl sameMx rfl) 0x204490 0x2044bd
    (by decide +kernel) rfl (by decide) rfl (.done ⟨h.same rfl rfl,?_⟩)
  simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_jbe,decide_eq_true_eq,
    h.value,h.saved.pos]
  <;> rfl

variable [Kernel.Proofs.NetworkConfig]

theorem probe (h : DentsCursor j u.val x) (pc : x.pc = 0x20449a) (nz : u ≠ 0)
    (fr : Frame FsRun.Metadata m x.ram) (hd : x.regs[14].toNat = dir.val) :
    Segment x (fun y => Loaded j u.val x y ∧
      ((y.pc = 0x204490 ∧ ¬ Candidate m dir x.regs[12].toNat u) ∨
        (y.pc = 0x2044bd ∧ Candidate m dir x.regs[12].toNat u))) := by
  have iff := eligible (pos := x.regs[12].toNat) fr nz hd
  refine Segment.bind (Segment.leaf (loadCandidate h pc u.isLt)) ?_
  rintro y ⟨a,step⟩
  split at step
  case isTrue eq => exact Segment.done ⟨a,.inl ⟨step,fun c => (iff.mp c).1 eq⟩⟩
  case isFalse live =>
    refine Segment.bind (Segment.leaf (a.links step u.isLt)) ?_
    rintro z ⟨b,link⟩
    split at link
    case isTrue eq => exact Segment.done ⟨b,.inl ⟨link,fun c => (iff.mp c).2.1 eq⟩⟩
    case isFalse linked =>
      refine Segment.bind (Segment.leaf (b.parent link u.isLt)) ?_
      rintro t ⟨c,parent⟩
      split at parent
      case isFalse ne => exact Segment.done ⟨c,.inl ⟨parent,fun hit => ne (iff.mp hit).2.2.1⟩⟩
      case isTrue matchDir =>
        refine Segment.weaken (Segment.leaf (c.offset parent)) ?_
        rintro v ⟨d,out⟩
        refine ⟨d,?_⟩
        split at out
        · exact .inl ⟨out,fun hit => Nat.not_lt.mpr (by assumption) (iff.mp hit).2.2.2⟩
        · exact .inr ⟨out,iff.mpr ⟨live,linked,matchDir,by omega⟩⟩

end Kernel.Proofs.Direct.ProcessFiles.Listing
