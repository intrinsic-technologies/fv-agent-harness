import Kernel.Proofs.FamilyVmRenamePut
import Kernel.Proofs.FamilyVmRenameFields
import Kernel.Proofs.FamilyPathsMkdirNameLoop

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Direct.LoaderBoundary (AvoidCert)
open Paths (inodeArea inodeWrite nameUpdate nameArea nameWrite nameEndEa)
open Paths.Remove (Room Change)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {m : Ram} {x : View} {o j d : Nat} {v : BitVec 8}

def newByte (m : Ram) (j : Nat) : BitVec 8 := memLoad m (bump j + 0x629540) 8

structure Writing (m : Ram) (o : Nat) (x : View) : Prop where
  sp : x.regs[4] = 0x123fee0
  bp : x.regs[5] = 0x123ff10
  base : x.regs[15] = BitVec.ofNat 64 (8296*o)
  ram : x.ram = m

def parentRam (m : Ram) (o d : Nat) : Ram :=
  memStore m (inodeAddr o + BitVec.ofNat 64 24) (BitVec.ofNat 32 d)

theorem Writing.parent (h : Writing m o x) (pc : x.pc = 0x204cd7) (ho : o < 256)
    (r14 : x.regs[14] = (BitVec.ofNat 32 d).setWidth 64) :
    PhysicalJournal.Cert 2 x (fun y => y.pc = 0x204ce0 ∧ y.regs[0] = bump 0 ∧
      Writing (parentRam m o d) o y) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204cd7 rfl unchanged rfl) with
    [Direct.Form.store32X,h.base,Resolve.parentEa,r14,narrow,h.ram]
  · exact (inodeArea ho).sub 24 4 (by decide)
  · exact inodeWrite (off := 24) (v := BitVec.ofNat 32 d) ho (by decide)
  jstep (markOther _ _ ip204cde rfl unchanged rfl) with []
  apply AvoidCert.done
  refine ⟨rfl,by simp [bump],?_,?_,?_,rfl⟩
  all_goals simp [h.sp,h.bp,h.base]

theorem Writing.probe (h : Writing m o x) (pc : x.pc = 0x204ce0)
    (ax : x.regs[0] = bump j) (hj : j < 60) :
    PhysicalJournal.Cert 3 x (fun y =>
      y.pc = (if newByte m j = 0 then 0x204d01 else 0x204ceb) ∧
      y.regs[0] = bump j ∧ y.regs[1].setWidth 8 = newByte m j ∧ Writing m o y) := by
  have area : Inside Inputs 0x629540 60 := by slot_guard []
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204ce0 rfl unchanged rfl) with [ax,h.ram]
  · rw [BitVec.add_comm]
    exact area.sub j 1 (by omega)
  jstep (markOther _ _ ip204ce7 rfl unchanged rfl) with
    [Direct.Form.test8,Direct.Form.legacyByte,Resolve.breg1,Resolve.low8]
  refine AvoidCert.jcc (markOther _ _ ip204ce9 rfl unchanged rfl) 0x204d01 0x204ceb
    (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,?_,?_,?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.test_je,beq_iff_eq]
    rfl
  all_goals simp [ax,newByte,h.sp,h.bp,h.base]

theorem Writing.store (h : Writing m o x) (pc : x.pc = 0x204ceb)
    (ax : x.regs[0] = bump j) (cl : x.regs[1].setWidth 8 = v) (ho : o < 256) (hj : j < 60) :
    PhysicalJournal.Cert 4 x (fun y =>
      y.pc = (if j+1 = 60 then 0x204cfc else 0x204ce0) ∧ y.regs[0] = bump (j+1) ∧
      Writing (nameUpdate m o j v) o y) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204ceb rfl unchanged rfl) with [h.base,ax,cl,h.ram,nameEndEa]
  · exact nameArea ho (Nat.le_of_lt hj)
  · exact nameWrite (v := v) ho (Nat.le_of_lt hj)
  jstep (markOther _ _ ip204cf3 rfl unchanged rfl) with [ax,bump_next]
  jstep (markOther _ _ ip204cf6 rfl unchanged rfl) with []
  refine AvoidCert.jcc (markOther _ _ ip204cfa rfl unchanged rfl) 0x204ce0 0x204cfc
    (by decide +kernel) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,?_,?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store]
    have test := bump_branch (limit := 60) (j+1) (by omega) (by decide) 0x204ce0 0x204cfc
    simp only [show j+1 = 60 ↔ j = 59 by omega] at test
    exact test
  all_goals simp [h.sp,h.bp,h.base]

theorem Writing.limit (h : Writing m o x) (pc : x.pc = 0x204cfc) :
    PhysicalJournal.Cert 1 x (fun y => y.pc = 0x204d01 ∧ y.regs[0] = bump 60 ∧ Writing m o y) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204cfc rfl unchanged rfl) with [h.ram]
  apply AvoidCert.done
  refine ⟨rfl,by simp [bump],?_,?_,?_,rfl⟩
  all_goals simp [h.sp,h.bp,h.base]

theorem Writing.finish (h : Writing m o x) (pc : x.pc = 0x204d01)
    (ax : x.regs[0] = bump j) (ho : o < 256) (hj : j ≤ 60) :
    PhysicalJournal.Cert 2 x (fun y => y.pc = 0x204d0c ∧ y.regs[4] = 0x123fee0 ∧
      y.regs[5] = 0x123ff10 ∧ y.ram = nameUpdate m o j 0) := by
  have low := SlotInit.move_low (k := j) (by omega)
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204d01 rfl unchanged rfl) with [ax,low,h.ram]
  jstep (markOther _ _ ip204d03 rfl unchanged rfl) with
    [Direct.Form.storeImm8,h.base,nameEndEa]
  · exact nameArea ho hj
  · exact nameWrite (v := 0#8) ho hj
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,rfl⟩
  all_goals simp [h.sp,h.bp]

theorem nameChange (lo : 4 ≤ o) (ho : o < 256) {s : Addr} (room : Room s) (hj : j ≤ 60)
    (v : BitVec 8) : Change o s m (nameUpdate m o j v) := by
  have addr := Resolve.field_toNat ho (k := j) (by omega)
  exact fieldChange lo ho room v (c := 40+j) (by rw [addr]; omega) (by omega) (by omega)

def Moved (n : Ram) (y : View) : Prop :=
  y.pc = 0x204d0c ∧ y.regs[4] = 0x123fee0 ∧ y.regs[5] = 0x123ff10 ∧ y.ram = n

theorem nameLoop (m : Ram) (lo : 4 ≤ o) (ho : o < 256) {s : Addr} (room : Room s)
    (fuel : Nat) (stop : j + fuel = 60) (hj : j < 60) :
    ∃ cost n, Change o s m n ∧
      ∀ x, Writing m o x → x.pc = 0x204ce0 → x.regs[0] = bump j →
        PhysicalJournal.Cert cost x (Moved n) := by
  induction fuel generalizing j m with
  | zero => omega
  | succ remaining ih =>
    by_cases nul : newByte m j = 0
    · refine ⟨3+2,_,nameChange lo ho room (Nat.le_of_lt hj) 0,
        fun x h pc ax => (h.probe pc ax hj).bind ?_⟩
      rintro y ⟨ip,atJ,_,r⟩
      exact r.finish (ip.trans (ite_eq_left nul)) atJ ho (Nat.le_of_lt hj)
    have written := nameChange (m := m) lo ho room (Nat.le_of_lt hj) (newByte m j)
    have advance : ∀ x, Writing m o x → x.pc = 0x204ce0 → x.regs[0] = bump j →
        PhysicalJournal.Cert (3+4) x (fun y =>
          y.pc = (if j+1 = 60 then 0x204cfc else 0x204ce0) ∧ y.regs[0] = bump (j+1) ∧
          Writing (nameUpdate m o j (newByte m j)) o y) := by
      intro x h pc ax
      refine (h.probe pc ax hj).bind ?_
      rintro y ⟨ip,atJ,cl,r⟩
      exact r.store (ip.trans (ite_eq_right nul)) atJ cl ho hj
    by_cases last : j+1 = 60
    · refine ⟨7+(1+2),_,written.trans (nameChange lo ho room (j := 60) (by decide) 0),
        fun x h pc ax => (advance x h pc ax).bind ?_⟩
      rintro y ⟨ip,_,r⟩
      refine (r.limit (ip.trans (ite_eq_left last))).bind ?_
      rintro z ⟨endPc,atLimit,t⟩
      exact t.finish endPc atLimit ho (by decide)
    obtain ⟨cost,n,change,run⟩ :=
      ih (j := j+1) (nameUpdate m o j (newByte m j)) (by omega) (by omega)
    refine ⟨7+cost,n,written.trans change,fun x h pc ax => (advance x h pc ax).bind ?_⟩
    rintro y ⟨ip,atNext,r⟩
    exact run y r (ip.trans (ite_eq_right last)) atNext

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename
