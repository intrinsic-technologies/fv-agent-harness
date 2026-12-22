import Kernel.Proofs.ProcessFilesListProbe

namespace Kernel.Proofs.Direct.ProcessFiles.Listing
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.KernelObjects.Ramfs (inoId)
open SlotModel.FsRun.FamilyFiles
open SlotModel.SysTransition.History (sameMx)
open SlotModel.SysTransition.Driver.Framed.FilePC (stamp)
open ProcessView.Files (Candidate Inode generation)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option pp.structureInstances false

variable {i j : Nat} {x y : View} {m : Ram} {dir u v : Inode}

theorem notSentinel (v : Inode) : BitVec.ofNat 32 v.val ≠ 0xffffffff := by
  intro eq
  have h := congrArg BitVec.toNat eq
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at h
  change v.val = 4294967295 at h
  omega

theorem emptyChoice (h : DentsCursor j i x) (pc : x.pc = 0x2044bd)
    (empty : x.regs[15].setWidth 32 = 0xffffffff) :
    SlotModel.SysTransition.Driver.Framed.FilePC.Proof 2 x (fun y => DentsCursor j i y ∧ Saved x y ∧ y.pc = 0x20447f) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip2044bd rfl sameMx rfl) with [Direct.PrepCert.Form.cmp32X]
  refine AvoidCert.jcc (stamp _ _ ip2044c1 rfl sameMx rfl) 0x20447f 0x2044c3
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨h.sp,h.bp,h.count,h.ax,h.cx,h.best⟩,⟨rfl,rfl,rfl⟩,?_⟩
  simp [StatusFlags.ofRFLAGS_store,empty] <;> rfl

theorem compareChoice (h : DentsCursor j i x) (pc : x.pc = 0x2044bd)
    (sel : x.regs[15].setWidth 32 = BitVec.ofNat 32 v.val) :
    SlotModel.SysTransition.Driver.Framed.FilePC.Proof 6 x (fun y => DentsCursor j i y ∧ Saved x y ∧ y.regs[15] = x.regs[15] ∧
      y.pc = if x.regs[2].toNat < (inoId x.ram v.val).toNat then 0x20447f else 0x2044d6) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip2044bd rfl sameMx rfl) with [Direct.PrepCert.Form.cmp32X]
  refine AvoidCert.jcc (stamp _ _ ip2044c1 rfl sameMx rfl) 0x20447f 0x2044c3
    (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hit =>
    exfalso
    simp only [StatusFlags.ofRFLAGS_store] at hit
    exact notSentinel v (sel.symm.trans ((dentsSentinel _).mp hit))
  slot_avoid_step (stamp _ _ ip2044c3 rfl sameMx rfl) with [Direct.Form.move32X,sel]
  slot_avoid_step (stamp _ _ ip2044c6 rfl sameMx rfl) with
    [Direct.Form.mulImm32,Direct.Form.mul_value,SlotModel.FsRun.Open.Mode.scale v.isLt]
  slot_avoid_step (stamp _ _ ip2044cd rfl sameMx rfl) with
    [Direct.Form.cmpRegMem64,Direct.Form.memCmp,Direct.PrepMap.Compare.regMem64,
      Direct.FsRecovery.Inode.id_ea]
  · exact (SlotModel.FsRecovery.Inode.first v.isLt).mono fun _ => SlotModel.Workspace.input
  refine AvoidCert.jcc (stamp _ _ ip2044d4 rfl sameMx rfl) 0x20447f 0x2044d6
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.count,by simpa using h.ax,
    by simpa using h.cx,by simpa using h.best⟩,⟨rfl,by simp,by simp⟩,by simp,?_⟩
  simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_jb,decide_eq_true_eq,inoId]
    <;> rfl

theorem takeChoice (h : DentsCursor j i x) (pc : x.pc = 0x20447f) (hi : i < 256) :
    SlotModel.SysTransition.Driver.Framed.FilePC.Proof 2 x (fun y => DentsCursor j i y ∧ Saved x y ∧ y.pc = 0x204490 ∧
      y.regs[15].setWidth 32 = BitVec.ofNat 32 i) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip20447f rfl sameMx rfl) with [Direct.Form.move32X,h.cx]
  slot_avoid_step (stamp _ _ ip204482 rfl sameMx rfl) with [Direct.Form.nop]
  apply AvoidCert.done
  refine ⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.count,by simpa using h.ax,
    by simpa using h.cx,.inr ⟨i,hi,by simp⟩⟩,⟨rfl,by simp,by simp⟩,rfl,by simp⟩

theorem skipChoice (h : DentsCursor j i x) (pc : x.pc = 0x2044d6) :
    SlotModel.SysTransition.Driver.Framed.FilePC.Proof 1 x (fun y => DentsCursor j i y ∧ Saved x y ∧ y.pc = 0x204490 ∧
      y.regs[15] = x.regs[15]) := by
  apply AvoidCert.atPc pc
  refine AvoidCert.jump (stamp _ _ ip2044d6 rfl sameMx rfl) 0x204490
    (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  exact ⟨⟨h.sp,h.bp,h.count,h.ax,h.cx,h.best⟩,⟨rfl,rfl,rfl⟩,rfl,rfl⟩

def Decided (m : Ram) (dir : Inode) (j i : Nat) (x y : View) : Prop :=
  DentsCursor j i y ∧ Saved x y ∧ y.pc = 0x204490 ∧
    Best m dir x.regs[12].toNat (i+1) (y.regs[15].setWidth 32)

variable [Kernel.Proofs.NetworkConfig]

theorem choose (hit : Loaded j u.val x y) (pc : y.pc = 0x2044bd)
    (fr : Frame FsRun.Metadata m x.ram)
    (c : Candidate m dir x.regs[12].toNat u)
    (best : Best m dir x.regs[12].toNat u.val (x.regs[15].setWidth 32)) :
    Segment y (Decided m dir j u.val x) := by
  rw [← hit.old] at best
  rcases best with ⟨empty,no⟩ | ⟨v,sel,old,least⟩
  · refine Segment.bind (Segment.leaf (emptyChoice hit.cursor pc empty)) ?_
    rintro z ⟨cur,mem,go⟩
    refine Segment.weaken (Segment.leaf (takeChoice cur go u.isLt)) ?_
    rintro t ⟨next,saved,out,idx⟩
    refine ⟨next,(hit.saved.trans mem).trans saved,out,?_⟩
    rw [idx]
    exact Best.insert c (Nat.le_refl _) fun w lt live => (no w lt live).elim
  refine Segment.bind (Segment.leaf (compareChoice (v := v) hit.cursor pc sel)) ?_
  rintro z ⟨cur,mem,kept,go⟩
  rw [hit.value,hit.saved.ram,readId fr u,readId fr v] at go
  split at go
  case isTrue smaller =>
    refine Segment.weaken (Segment.leaf (takeChoice cur go u.isLt)) ?_
    rintro t ⟨next,saved,out,idx⟩
    refine ⟨next,(hit.saved.trans mem).trans saved,out,?_⟩
    rw [idx]
    exact Best.insert c (Nat.le_refl _) fun w lt live =>
      Nat.le_trans (Nat.le_of_lt smaller) (least w lt live)
  case isFalse larger =>
    refine Segment.weaken (Segment.leaf (skipChoice cur go)) ?_
    rintro t ⟨next,saved,out,idx⟩
    refine ⟨next,(hit.saved.trans mem).trans saved,out,?_⟩
    rw [idx,kept,sel]
    exact Best.insert old (Nat.le_of_not_lt larger) least

theorem select (h : DentsCursor j u.val x) (pc : x.pc = 0x20449a) (nz : u ≠ 0)
    (fr : Frame FsRun.Metadata m x.ram) (hd : x.regs[14].toNat = dir.val)
    (best : Best m dir x.regs[12].toNat u.val (x.regs[15].setWidth 32)) :
    Segment x (Decided m dir j u.val x) := by
  refine Segment.bind (probe h pc nz fr hd) ?_
  rintro y ⟨loaded,⟨out,miss⟩ | ⟨take,hit⟩⟩
  · refine Segment.done ?_
    refine ⟨loaded.cursor,loaded.saved,out,?_⟩
    rw [loaded.old]
    exact best.reject miss
  · exact choose loaded take fr hit best

end Kernel.Proofs.Direct.ProcessFiles.Listing
