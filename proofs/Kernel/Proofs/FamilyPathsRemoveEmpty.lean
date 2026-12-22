import Kernel.Proofs.FamilyPathsRemoveScan

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Direct.LoaderBoundary (AvoidCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {i : Fin 16} {rs : Regs} {m : Ram} {x : View} {j : Nat}

theorem Selected.childFlag (h : Selected .rmdir i rs m j x)
    (pc : x.pc = 0x2048c1) {flag : BitVec 8} (dl : x.regs[2].setWidth 8 = flag) :
    PhysicalJournal.Cert 3 x (fun y =>
      y.pc = (if flag &&& 1 = 0 then 0x2048d1 else 0x2047ef) ∧
      y.regs[0] = 0xffffffffffffffd9 ∧ Selected .rmdir i rs m j y) := by
  have readIdx (r : Regs) : r[Kind.rmdir.index] = r[7] := rfl
  have readOff (r : Regs) : r[Kind.rmdir.offsetReg] = r[1] := rfl
  have idx : x.regs[7] = (BitVec.ofNat 32 j).setWidth 64 := h.index
  have off : x.regs[1] = BitVec.ofNat 64 (8296*j) := h.offset
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip2048c1 rfl unchanged rfl) with []
  jstep (markOther _ _ ip2048c8 rfl unchanged rfl) with [Direct.Form.testF6,dlByte,dl]
  refine AvoidCert.jcc32 (markOther _ _ ip2048cb rfl unchanged rfl) 0x2047ef 0x2048d1
    (by decide +kernel) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,by simp,⟨?_,?_,?_,?_,h.ram⟩,?_,?_⟩
  · simp only [StatusFlags.ofRFLAGS_store,mkdirDeniedBranch,Bool.not_eq_true',
      beq_eq_false_iff_ne,ite_not]
    rfl
  all_goals simp [readIdx,readOff,h.sp,h.bp,h.bx,h.stride,idx,off]

theorem Selected.empty (h : Selected .rmdir i rs m j x) (pc : x.pc = 0x20487c)
    (exit : Exit rs m) :
    (∃ cost, PhysicalJournal.Cert cost x (PathReturn rs 0xffffffffffffffd9 m)) ∨
    (∃ cost, PhysicalJournal.Cert cost x (fun y => y.pc = 0x2048d1 ∧ Selected .rmdir i rs m j y)) := by
  obtain ⟨cost,flag,scan⟩ := h.scan pc
  have checked : PhysicalJournal.Cert (cost+3) x (fun y =>
      y.pc = (if flag &&& 1 = 0 then 0x2048d1 else 0x2047ef) ∧
      y.regs[0] = 0xffffffffffffffd9 ∧ Selected .rmdir i rs m j y) := by
    refine scan.bind (m := 3) ?_
    rintro y ⟨rip,dl,s⟩
    exact s.childFlag rip dl
  by_cases empty : flag &&& 1 = 0
  · refine .inr ⟨_,checked.weaken ?_⟩
    rintro y ⟨rip,_,s⟩
    exact ⟨rip.trans (ite_eq_left empty),s⟩
  · refine .inl ⟨cost+3+4,checked.bind (m := 4) ?_⟩
    rintro y ⟨rip,ax,s⟩
    exact exit.restore (q := .rmdir) (rip.trans (ite_eq_right empty)) s.sp s.stride ax s.ram

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
