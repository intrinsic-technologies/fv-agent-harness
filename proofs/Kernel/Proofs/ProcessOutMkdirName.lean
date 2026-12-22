import Kernel.Proofs.ProcessOutMkdirHeader

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.MkdirOutside
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds fieldAddr_toNat)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (OtherSite markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Direct.LoaderBoundary (AvoidCert Avoids)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {m : Ram} {x : View} {i : Nat}

variable {j : Nat} {v : BitVec 8}

private theorem writeByte (hi : i < 256) (hj : j ≤ 60) :
    Avoids (Kept i 24) (Write.store (Resolve.nameField i + bump j) v).journal := by
  have addr := Resolve.field_toNat hi (k := j) (by omega)
  exact fieldStore (d := 40+j) hi (by omega) (by omega) (by omega)

private theorem probeName (h : MkdirWriting m i x) (pc : x.pc = 0x204750)
    (ax : x.regs[0] = bump j) (hj : j < 60) :
    Code i 24 3 x (fun y =>
      y.pc = (if nameByte m j = 0 then 0x20476d else 0x20475b) ∧
      y.regs[0] = bump j ∧ y.regs[1].setWidth 8 = nameByte m j ∧ MkdirWriting m i y) := by
  have area : Inside Inputs 0x629400 60 := by slot_guard []
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204750 rfl unchanged rfl) with [ax,h.ram]
  · rw [BitVec.add_comm]
    exact area.sub j 1 (by omega)
  jstep (markOther _ _ ip204757 rfl unchanged rfl) with
    [Direct.Form.test8,Direct.Form.legacyByte,Resolve.breg1,Resolve.low8]
  refine AvoidCert.jcc (markOther _ _ ip204759 rfl unchanged rfl) 0x20476d 0x20475b
    (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.test_je,beq_iff_eq]
    rfl
  all_goals simp [ax,nameByte,h.sp,h.bp,h.bx,h.name,h.idx,h.id]

private theorem storeName (h : MkdirWriting m i x) (pc : x.pc = 0x20475b)
    (ax : x.regs[0] = bump j) (cl : x.regs[1].setWidth 8 = v) (hi : i < 256) (hj : j < 60) :
    Code i 24 4 x (fun y =>
      y.pc = (if j+1 = 60 then 0x204768 else 0x204750) ∧ y.regs[0] = bump (j+1) ∧
      MkdirWriting (nameUpdate m i j v) i y) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip20475b rfl unchanged rfl) with [h.name,ax,cl,h.ram]
  · exact nameArea hi (Nat.le_of_lt hj)
  · exact writeByte (v := v) hi (Nat.le_of_lt hj)
  jstep (markOther _ _ ip20475f rfl unchanged rfl) with [ax,bump_next]
  jstep (markOther _ _ ip204762 rfl unchanged rfl) with []
  refine AvoidCert.jcc (markOther _ _ ip204766 rfl unchanged rfl) 0x204750 0x204768
    (by decide +kernel) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store]
    have test := bump_branch (limit := 60) (j+1) (by omega) (by decide) 0x204750 0x204768
    simp only [show j+1 = 60 ↔ j = 59 by omega] at test
    exact test
  all_goals simp [h.sp,h.bp,h.bx,h.name,h.idx,h.id]

private theorem endName (h : MkdirWriting m i x) (pc : x.pc = 0x20476d)
    (ax : x.regs[0] = bump j) (hi : i < 256) (hj : j ≤ 60) :
    Code i 24 3 x (fun y => y.pc = 0x20477a ∧ y.regs[0] = bump i ∧
      y.regs[4] = 0x123fec0 ∧ y.regs[15] = 0 ∧ y.ram = nameUpdate m i j 0) := by
  have low := SlotInit.move_low (k := j) (by omega)
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip20476d rfl unchanged rfl) with [ax,low,h.ram]
  jstep (markOther _ _ ip20476f rfl unchanged rfl) with
    [SlotModel.Form.legacyStoreImm8,h.bx,nameEndEa]
  · exact nameArea hi hj
  · exact writeByte (v := 0#8) hi hj
  jstep (markOther _ _ ip204777 rfl unchanged rfl) with [h.idx]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  all_goals simp [h.sp,h.id]

private theorem limitName (h : MkdirWriting m i x) (pc : x.pc = 0x204768) :
    Code i 24 1 x (fun y =>
      y.pc = 0x20476d ∧ y.regs[0] = bump 60 ∧ MkdirWriting m i y) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204768 rfl unchanged rfl) with [h.ram]
  apply AvoidCert.done
  refine ⟨rfl,by simp [bump],?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals simp [h.sp,h.bp,h.bx,h.name,h.idx,h.id]

private theorem nameLoop (m : Ram) (hi : i < 256) (fuel : Nat) (stop : j + fuel = 60)
    (hj : j < 60) :
    ∃ cost n, Frame (nameOutside i) m n ∧
      ∀ x, MkdirWriting m i x → x.pc = 0x204750 → x.regs[0] = bump j →
        Code i 24 cost x (MkdirNamed n i) := by
  induction fuel generalizing j m with
  | zero => omega
  | succ remaining ih =>
    by_cases nul : nameByte m j = 0
    · refine ⟨3+3,_,nameFrame m 0 hi (Nat.le_of_lt hj),
        fun x h pc ax => (probeName h pc ax hj).bind ?_⟩
      rintro y ⟨ip,atJ,_,r⟩
      exact endName r (ip.trans (ite_eq_left nul)) atJ hi (Nat.le_of_lt hj)
    have written := nameFrame m (nameByte m j) hi (Nat.le_of_lt hj)
    have advance : ∀ x, MkdirWriting m i x → x.pc = 0x204750 → x.regs[0] = bump j →
        Code i 24 (3+4) x (fun y =>
          y.pc = (if j+1 = 60 then 0x204768 else 0x204750) ∧ y.regs[0] = bump (j+1) ∧
          MkdirWriting (nameUpdate m i j (nameByte m j)) i y) := by
      intro x h pc ax
      refine (probeName h pc ax hj).bind ?_
      rintro y ⟨ip,atJ,cl,r⟩
      exact storeName r (ip.trans (ite_eq_right nul)) atJ cl hi hj
    by_cases last : j+1 = 60
    · refine ⟨7+(1+3),_,written.trans (nameFrame _ 0 hi (j := 60) (by decide)),
        fun x h pc ax => (advance x h pc ax).bind ?_⟩
      rintro y ⟨ip,_,r⟩
      refine (limitName r (ip.trans (ite_eq_left last))).bind ?_
      rintro z ⟨endPc,atLimit,t⟩
      exact endName t endPc atLimit hi (by decide)
    obtain ⟨cost,n,frame,run⟩ :=
      ih (j := j+1) (nameUpdate m i j (nameByte m j)) (by omega) (by omega)
    refine ⟨7+cost,n,written.trans frame,fun x h pc ax => (advance x h pc ax).bind ?_⟩
    rintro y ⟨ip,atNext,r⟩
    exact run y r (ip.trans (ite_eq_right last)) atNext

theorem publish (h : MkdirWriting m i x) (pc : x.pc = 0x20473f) (hi : i < 256) :
    ∃ cost n, Frame (nameOutside i) (memStore m (inodeAddr i + 28) 1#32) n ∧
      Code i 24 (3+cost) x (MkdirNamed n i) := by
  obtain ⟨cost,n,frame,run⟩ :=
    nameLoop (memStore m (inodeAddr i + 28) 1#32) hi 60 (j := 0) rfl (by decide)
  refine ⟨cost,n,frame,(linkOne h pc hi).bind ?_⟩
  rintro z ⟨ip,ax,t⟩
  exact run z t ip ax

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.MkdirOutside
