import Kernel.Proofs.FsSyscallOpenIdentify
import Kernel.Proofs.FamilyPathsMkdirNameLoop

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Direct.LoaderBoundary (AvoidCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {m : Ram} {x : View} {i j : Nat} {v : BitVec 8}

theorem OpenWriting.probeName (h : OpenWriting m i x) (pc : x.pc = 0x203c10)
    (ax : x.regs[0] = bump j) (hj : j < 60) :
    PhysicalJournal.Cert 3 x (fun y =>
      y.pc = (if Paths.nameByte m j = 0 then 0x203c2b else 0x203c19) ∧
      y.regs[0] = bump j ∧ y.regs[1].setWidth 8 = Paths.nameByte m j ∧ OpenWriting m i y) := by
  have area : Inside Inputs 0x629400 60 := by slot_guard []
  have ea : (0x629400#64 : Addr) + bump j = bump j + 0x629400#64 := BitVec.add_comm _ _
  apply AvoidCert.atPc pc
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c10 rfl unchanged rfl) with
    [ax,h.name,h.ram,Direct.Form.read8X,Direct.Form.zeroLoad,View.ea,ea]
  · rw [BitVec.add_comm]
    exact area.sub j 1 (by omega)
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c15 rfl unchanged rfl) with
    [Direct.Form.test8,Direct.Form.legacyByte,Resolve.breg1,Resolve.low8]
  refine AvoidCert.jcc (markOther _ _ FsRun.OpenAlloc.ip203c17 rfl unchanged rfl) 0x203c2b 0x203c19
    (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.test_je,beq_iff_eq]
    rfl
  all_goals simp [ax,Paths.nameByte,h.sp,h.bp,h.bx,h.name,h.idx,h.field,h.id]

theorem OpenWriting.storeName (h : OpenWriting m i x) (pc : x.pc = 0x203c19)
    (ax : x.regs[0] = bump j) (cl : x.regs[1].setWidth 8 = v) (hi : i < 256) (hj : j < 60) :
    PhysicalJournal.Cert 4 x (fun y =>
      y.pc = (if j+1 = 60 then 0x203c26 else 0x203c10) ∧ y.regs[0] = bump (j+1) ∧
      OpenWriting (Paths.nameUpdate m i j v) i y) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c19 rfl unchanged rfl) with [h.field,ax,cl,h.ram]
  · exact Paths.nameArea hi (Nat.le_of_lt hj)
  · exact Paths.nameWrite (v := v) hi (Nat.le_of_lt hj)
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c1d rfl unchanged rfl) with [ax,bump_next]
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c20 rfl unchanged rfl) with []
  refine AvoidCert.jcc (markOther _ _ FsRun.OpenAlloc.ip203c24 rfl unchanged rfl) 0x203c10 0x203c26
    (by decide +kernel) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store]
    have test := bump_branch (limit := 60) (j+1) (by omega) (by decide) 0x203c10 0x203c26
    simp only [show j+1 = 60 ↔ j = 59 by omega] at test
    exact test
  all_goals simp [h.sp,h.bp,h.bx,h.name,h.idx,h.field,h.id]

theorem OpenWriting.endName (h : OpenWriting m i x) (pc : x.pc = 0x203c2b)
    (ax : x.regs[0] = bump j) (hi : i < 256) (hj : j ≤ 60) :
    PhysicalJournal.Cert 2 x (fun y => y.pc = 0x203c35 ∧
      OpenWriting (Paths.nameUpdate m i j 0) i y) := by
  have low := SlotInit.move_low (k := j) (by omega)
  apply AvoidCert.atPc pc
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c2b rfl unchanged rfl) with [ax,low,h.ram]
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c2d rfl unchanged rfl) with
    [SlotModel.Form.legacyStoreImm8,h.bx,Paths.nameEndEa]
  · exact Paths.nameArea hi hj
  · exact Paths.nameWrite (v := 0#8) hi hj
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals simp [h.sp,h.bp,h.bx,h.name,h.idx,h.field,h.id]

theorem OpenWriting.limitName (h : OpenWriting m i x) (pc : x.pc = 0x203c26) :
    PhysicalJournal.Cert 1 x (fun y =>
      y.pc = 0x203c2b ∧ y.regs[0] = bump 60 ∧ OpenWriting m i y) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ FsRun.OpenAlloc.ip203c26 rfl unchanged rfl) with [h.ram]
  apply AvoidCert.done
  refine ⟨rfl,by simp [bump],?_,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals simp [h.sp,h.bp,h.bx,h.name,h.idx,h.field,h.id]

def OpenNamed (n : Ram) (i : Nat) (y : View) : Prop :=
  y.pc = 0x203c35 ∧ OpenWriting n i y

theorem openNameLoop (m : Ram) (hi : i < 256) (fuel : Nat) (stop : j + fuel = 60)
    (hj : j < 60) :
    ∃ cost n, Frame (Paths.nameOutside i) m n ∧
      ∀ x, OpenWriting m i x → x.pc = 0x203c10 → x.regs[0] = bump j →
        PhysicalJournal.Cert cost x (OpenNamed n i) := by
  induction fuel generalizing j m with
  | zero => omega
  | succ remaining ih =>
    by_cases nul : Paths.nameByte m j = 0
    · refine ⟨3+2,_,Paths.nameFrame m 0 hi (Nat.le_of_lt hj),
        fun x h pc ax => AvoidCert.bind (n := 3) (k := 2) (h.probeName pc ax hj) ?_⟩
      rintro y ⟨ip,atJ,_,r⟩
      exact r.endName (ip.trans (ite_eq_left nul)) atJ hi (Nat.le_of_lt hj)
    have written := Paths.nameFrame m (Paths.nameByte m j) hi (Nat.le_of_lt hj)
    have advance : ∀ x, OpenWriting m i x → x.pc = 0x203c10 → x.regs[0] = bump j →
        PhysicalJournal.Cert (3+4) x (fun y =>
          y.pc = (if j+1 = 60 then 0x203c26 else 0x203c10) ∧ y.regs[0] = bump (j+1) ∧
          OpenWriting (Paths.nameUpdate m i j (Paths.nameByte m j)) i y) := by
      intro x h pc ax
      refine AvoidCert.bind (n := 3) (k := 4) (h.probeName pc ax hj) ?_
      rintro y ⟨ip,atJ,cl,r⟩
      exact r.storeName (ip.trans (ite_eq_right nul)) atJ cl hi hj
    by_cases last : j+1 = 60
    · refine ⟨7+(1+2),_,written.trans (Paths.nameFrame _ 0 hi (j := 60) (by decide)),
        fun x h pc ax => AvoidCert.bind (n := 7) (k := 1+2) (advance x h pc ax) ?_⟩
      rintro y ⟨ip,_,r⟩
      refine AvoidCert.bind (n := 1) (k := 2) (r.limitName (ip.trans (ite_eq_left last))) ?_
      rintro z ⟨endPc,atLimit,t⟩
      exact t.endName endPc atLimit hi (by decide)
    obtain ⟨cost,n,frame,run⟩ :=
      ih (j := j+1) (Paths.nameUpdate m i j (Paths.nameByte m j)) (by omega) (by omega)
    refine ⟨7+cost,n,written.trans frame,
      fun x h pc ax => AvoidCert.bind (n := 7) (k := cost) (advance x h pc ax) ?_⟩
    rintro y ⟨ip,atNext,r⟩
    exact run y r (ip.trans (ite_eq_right last)) atNext

theorem OpenCleared.named (h : OpenCleared m i x) (hi : i < 256) :
    ∃ cost n, Frame (Paths.nameOutside i) (openHeadRam x.ram i) n ∧
      PhysicalJournal.Cert (14+cost) x (OpenNamed n i) := by
  obtain ⟨cost,n,frame,run⟩ := openNameLoop (openHeadRam x.ram i) hi 60 (j := 0) rfl (by decide)
  refine ⟨cost,n,frame,AvoidCert.bind (n := 14) (k := cost) (h.header hi) ?_⟩
  rintro z ⟨ip,ax,t⟩
  exact run z t ip ax

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
