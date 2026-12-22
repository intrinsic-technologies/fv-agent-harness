import Kernel.Proofs.ProcessFilesListSelect

namespace Kernel.Proofs.Direct.ProcessFiles.Listing
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Direct.LoaderBoundary (AvoidCert)
open SlotModel.FsRun.FamilyFiles
open SlotModel.SysTransition.History (sameMx)
open SlotModel.SysTransition.Driver.Framed.FilePC (stamp)
open ProcessView.Files (Inode)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {i j : Nat} {x : View} {m : Ram} {dir : Inode}

theorem beginScan (h : DentsCount j x) (pc : x.pc = 0x20446b) :
    SlotModel.SysTransition.Driver.Framed.FilePC.Proof 4 x (fun y => DentsCursor j 1 y ∧ Saved x y ∧ y.pc = 0x20449a ∧
      y.regs[15].setWidth 32 = 0xffffffff) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip20446b rfl sameMx rfl) with [Direct.Form.imm32X,Direct.Form.assign]
  slot_avoid_step (stamp _ _ ip204471 rfl sameMx rfl) with []
  slot_avoid_step (stamp _ _ ip204478 rfl sameMx rfl) with []
  refine AvoidCert.jump (stamp _ _ ip20447d rfl sameMx rfl) 0x20449a
    (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.count,?_,?_,.inl ?_⟩,
    ⟨rfl,by simp,by simp⟩,rfl,by simp⟩
  · simp [dentsDelta]
  · simp
  · simp

theorem advance (h : DentsCursor j i x) (pc : x.pc = 0x204490) (hi : i < 256) :
    SlotModel.SysTransition.Driver.Framed.FilePC.Proof 3 x (fun y => DentsCursor j (i+1) y ∧ Saved x y ∧ y.regs[15] = x.regs[15] ∧
      y.pc = if i = 255 then 0x2044e0 else 0x20449a) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip204490 rfl sameMx rfl) with [Direct.Form.inc32,h.cx,Direct.Form.inc_value]
  slot_avoid_step (stamp _ _ ip204492 rfl sameMx rfl) with [Direct.UserCopy.Leaf.addRax,h.ax]
  refine AvoidCert.jcc (stamp _ _ ip204498 rfl sameMx rfl) 0x2044e0 0x20449a
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.count,?_,?_,
    by simpa using h.best⟩,⟨rfl,by simp,by simp⟩,by simp,?_⟩
  · simpa [Direct.Form.add_value] using dentsDeltaNext i
  · simp [BitVec.ofNat_add]
  · simp only [StatusFlags.ofRFLAGS_store]
    change (if (addSpec (dentsDelta i) 8296).2.ZF then (0x2044e0 : Addr) else 0x20449a) = _
    rw [dentsStop hi]
    simp

def Scanned (m : Ram) (dir : Inode) (j : Nat) (x y : View) : Prop :=
  DentsCursor j 256 y ∧ Saved x y ∧ y.pc = 0x2044e0 ∧
    Best m dir y.regs[12].toNat 256 (y.regs[15].setWidth 32)

variable [Kernel.Proofs.NetworkConfig]

theorem scan {i : Nat} {x : View} (h : DentsCursor j i x) (pc : x.pc = 0x20449a) (lo : 0 < i) (hi : i < 256)
    (fr : Frame FsRun.Metadata m x.ram) (hd : x.regs[14].toNat = dir.val)
    (best : Best m dir x.regs[12].toNat i (x.regs[15].setWidth 32)) :
    Segment x (Scanned m dir j x) := by
  have nz : (⟨i,hi⟩ : Inode) ≠ 0 := fun eq => Nat.ne_of_gt lo (congrArg Fin.val eq)
  refine Segment.bind (select (u := ⟨i,hi⟩) h pc nz fr hd best) ?_
  rintro y ⟨cur,mem,inc,sel⟩
  refine Segment.bind (Segment.leaf (advance (i := i) cur inc hi)) ?_
  rintro z ⟨next,saved,old,step⟩
  have kept := mem.trans saved
  have inv : Best m dir z.regs[12].toNat (i+1) (z.regs[15].setWidth 32) := by
    rw [kept.pos,old]; exact sel
  split at step
  case isTrue last =>
    subst i
    exact Segment.done ⟨next,kept,step,inv⟩
  case isFalse more =>
    have nextBound : i+1 < 256 := by omega
    refine Segment.weaken (scan (i := i+1) (x := z) next step (Nat.succ_pos i) nextBound
      (by rw [kept.ram]; exact fr) (by rw [kept.dir]; exact hd) inv) ?_
    rintro t ⟨last,suffix,stop,final⟩
    exact ⟨last,kept.trans suffix,stop,final⟩
termination_by 256 - i
decreasing_by omega

theorem endScan (h : DentsCursor j 256 x) (pc : x.pc = 0x2044e0)
    (best : Best m dir x.regs[12].toNat 256 (x.regs[15].setWidth 32)) :
    Segment x (fun y => DentsCount j y ∧ Saved x y ∧ Pick m dir x.regs[12].toNat y) := by
  rcases best with ⟨empty,no⟩ | ⟨u,sel,live,least⟩
  · refine Segment.leaf (cost := 4) ?_
    apply AvoidCert.atPc pc
    slot_avoid_step (stamp _ _ ip2044e0 rfl sameMx rfl) with [Direct.PrepCert.Form.cmp32X]
    refine AvoidCert.jcc32 (stamp _ _ ip2044e4 rfl sameMx rfl) 0x204457 0x2044ea
      (by decide +kernel) rfl (by decide) rfl ?_
    split
    case isFalse miss =>
      simp only [StatusFlags.ofRFLAGS_store] at miss
      exact False.elim (miss ((dentsSentinel _).mpr empty))
    slot_avoid_step (stamp _ _ ip204457 rfl sameMx rfl) with [Direct.PrepCert.Form.cmp32X]
    refine AvoidCert.jcc32 (stamp _ _ ip20445b rfl sameMx rfl) 0x20459d 0x204461
      (by decide +kernel) rfl (by decide) rfl ?_
    apply AvoidCert.done
    refine ⟨⟨h.sp,h.bp,h.count⟩,⟨rfl,rfl,rfl⟩,.inl ⟨?_,fun v => no v v.isLt⟩⟩
    simp [StatusFlags.ofRFLAGS_store,empty] <;> rfl
  refine Segment.leaf (cost := 2) ?_
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip2044e0 rfl sameMx rfl) with [Direct.PrepCert.Form.cmp32X]
  refine AvoidCert.jcc32 (stamp _ _ ip2044e4 rfl sameMx rfl) 0x204457 0x2044ea
    (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hit =>
    simp only [StatusFlags.ofRFLAGS_store] at hit
    exact False.elim (notSentinel u (sel.symm.trans ((dentsSentinel _).mp hit)))
  apply AvoidCert.done
  exact ⟨⟨h.sp,h.bp,h.count⟩,⟨rfl,rfl,rfl⟩,.inr ⟨rfl,u,sel,live,fun v => least v v.isLt⟩⟩

theorem lookup (count : DentsCount j x) (pc : x.pc = 0x20446b)
    (fr : Frame FsRun.Metadata m x.ram) (hd : x.regs[14].toNat = dir.val) :
    Segment x (fun y => DentsCount j y ∧ Saved x y ∧ Pick m dir x.regs[12].toNat y) := by
  refine Segment.bind (Segment.leaf (beginScan count pc)) ?_
  rintro y ⟨first,mem,go,empty⟩
  refine Segment.bind (scan (m := m) (dir := dir) first go (by decide) (by decide)
    (by rw [mem.ram]; exact fr) (by rw [mem.dir]; exact hd) (by rw [empty]; exact Best.first)) ?_
  rintro z ⟨last,saved,stop,best⟩
  refine Segment.weaken (endScan last stop best) ?_
  rintro t ⟨n,post,pick⟩
  have kept := mem.trans saved
  rw [kept.pos] at pick
  exact ⟨n,kept.trans post,pick⟩

theorem search : Search := by
  intro w e sig b k a j m dir handler rd kc count pc _ fr hd
  obtain ⟨cost,path⟩ := lookup count pc fr hd (b := b) (k := k) handler rd kc (.refl _)
  refine ⟨cost,Resume.PlanCost.weaken path ?_⟩
  rintro t c ⟨seg,y,⟨n,kept,pick⟩,mt⟩
  refine ⟨seg,?_,n.transfer mt,?_,?_,?_⟩
  · rw [← kept.ram]; exact mt.mem
  · rw [mt.regs,kept.dir]
  · rw [mt.regs,kept.pos]
  · unfold Pick
    rw [mt.pc,mt.regs]
    exact pick

end Kernel.Proofs.Direct.ProcessFiles.Listing
