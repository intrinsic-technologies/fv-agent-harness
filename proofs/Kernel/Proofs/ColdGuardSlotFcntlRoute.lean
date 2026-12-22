import Kernel.Proofs.ColdGuardSlotFcntlLookup

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def target (cmd : Addr) : Addr :=
  if cmd = 0 ∨ cmd = 0x406 then 0x202f27 else
  if cmd = 1 then 0x202f0a else
  if cmd = 2 then 0x202f4c else 0x202ef1

def routeCost (cmd : Addr) : Nat :=
  if cmd = 0 ∨ cmd = 2 then 5 else 7

variable {x : View}

theorem highCmd (pc : x.pc = 0x202f18)
    (big : condHolds 15 (cmpSpec x.regs[2] 1) = true) :
    Cert (if x.regs[2] = 2 then 2 else 4) x
      (fun y => y.pc = target x.regs[2] ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  have nz : x.regs[2] ≠ 0 := by intro e; rw [e] at big; exact absurd big (by decide)
  have no : x.regs[2] ≠ 1 := by intro e; rw [e] at big; exact absurd big (by decide)
  apply Cert.atPc pc
  by_cases two : x.regs[2] = 2
  · rw [ite_eq_left two]
    refine .issue ip202f18 rfl trivial fun _ => ?_
    change Cert 1 ⟨0x202f1c,x.regs,(cmpSpec x.regs[2] 2).store x.flags,x.ram⟩ _
    refine Cert.jcc ip202f1c 0x202f4c 0x202f1e (by decide) rfl (by decide) rfl ?_
    refine .done ⟨?_,rfl,rfl⟩
    simp only [StatusFlags.ofRFLAGS_store,two]
    decide
  · rw [ite_eq_right two]
    refine .issue ip202f18 rfl trivial fun _ => ?_
    change Cert 3 ⟨0x202f1c,x.regs,(cmpSpec x.regs[2] 2).store x.flags,x.ram⟩ _
    refine Cert.jcc ip202f1c 0x202f4c 0x202f1e (by decide) rfl (by decide) rfl ?_
    simp only [StatusFlags.ofRFLAGS_store,condHolds_4,cmpSpec_ZF,beq_iff_eq,ite_eq_right two]
    refine .issue ip202f1e rfl trivial fun _ => ?_
    change Cert 1 ⟨0x202f25,x.regs,(cmpSpec x.regs[2] 0x406).store
      ((cmpSpec x.regs[2] 2).store x.flags),x.ram⟩ _
    refine Cert.jcc ip202f25 0x202ef1 0x202f27 (by decide +kernel) rfl (by decide) rfl ?_
    refine .done ⟨?_,rfl,rfl⟩
    simp only [StatusFlags.ofRFLAGS_store,neq_branch,Bool.not_eq_true',beq_eq_false_iff_ne]
    by_cases dup : x.regs[2] = 0x406
    · rw [dup]; decide
    · have bad : ¬ (x.regs[2] = 0 ∨ x.regs[2] = 0x406) := fun h => h.elim nz dup
      rw [ite_eq_left dup,target,ite_eq_right bad,ite_eq_right no,ite_eq_right two]

theorem lowCmd (pc : x.pc = 0x202eff)
    (small : condHolds 15 (cmpSpec x.regs[2] 1) ≠ true) :
    Cert (if x.regs[2] = 0 then 2 else 4) x
      (fun y => y.pc = target x.regs[2] ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  have nd : x.regs[2] ≠ 0x406 := by intro e; rw [e] at small; exact small (by decide)
  have nt : x.regs[2] ≠ 2 := by intro e; rw [e] at small; exact small (by decide)
  apply Cert.atPc pc
  by_cases z : x.regs[2] = 0
  · rw [ite_eq_left z]
    refine .issue ip202eff rfl trivial fun q => ?_
    change Cert 1 ⟨0x202f02,x.regs,(testSpec (oracleBit q.oracle)
      x.regs[2] x.regs[2]).store x.flags,x.ram⟩ _
    refine Cert.jcc ip202f02 0x202f27 0x202f04 (by decide) rfl (by decide) rfl ?_
    refine .done ⟨?_,rfl,rfl⟩
    simp only [StatusFlags.ofRFLAGS_store,Direct.Form.test_equal,z]
    decide
  · rw [ite_eq_right z]
    refine .issue ip202eff rfl trivial fun q => ?_
    change Cert 3 ⟨0x202f02,x.regs,(testSpec (oracleBit q.oracle)
      x.regs[2] x.regs[2]).store x.flags,x.ram⟩ _
    refine Cert.jcc ip202f02 0x202f27 0x202f04 (by decide) rfl (by decide) rfl ?_
    simp only [StatusFlags.ofRFLAGS_store,Direct.Form.test_equal,beq_iff_eq,ite_eq_right z]
    refine .issue ip202f04 rfl trivial fun _ => ?_
    change Cert 1 ⟨0x202f08,x.regs,(cmpSpec x.regs[2] 1).store
      ((testSpec (oracleBit q.oracle) x.regs[2] x.regs[2]).store x.flags),x.ram⟩ _
    refine Cert.jcc ip202f08 0x202ef1 0x202f0a (by decide +kernel) rfl (by decide) rfl ?_
    refine .done ⟨?_,rfl,rfl⟩
    simp only [StatusFlags.ofRFLAGS_store,neq_branch,Bool.not_eq_true',beq_eq_false_iff_ne]
    by_cases one : x.regs[2] = 1
    · rw [one]; decide
    · have bad : ¬ (x.regs[2] = 0 ∨ x.regs[2] = 0x406) := fun h => h.elim z nd
      rw [ite_eq_left one,target,ite_eq_right bad,ite_eq_right one,ite_eq_right nt]

theorem route (pc : x.pc = 0x202ef2) :
    Cert (routeCost x.regs[2]) x (Checked x (target x.regs[2]) (-22)) := by
  have initial : Cert 3 x (fun y =>
      y.pc = (if condHolds 15 (cmpSpec x.regs[2] 1) then 0x202f18 else 0x202eff) ∧
      y.regs = Vector.set x.regs 0 (-22) ∧ y.ram = x.ram) := by
    apply Cert.atPc pc
    refine .issue ip202ef2 rfl trivial fun _ => ?_
    change Cert 2 ⟨0x202ef9,Vector.set x.regs 0 (-22),x.flags,x.ram⟩ _
    refine .issue ip202ef9 rfl trivial fun _ => ?_
    change Cert 1 ⟨0x202efd,Vector.set x.regs 0 (-22),
      (cmpSpec ((Vector.set x.regs 0 (-22))[2]) 1).store x.flags,x.ram⟩ _
    refine Cert.jcc ip202efd 0x202f18 0x202eff (by decide) rfl (by decide) rfl ?_
    refine .done ⟨?_,rfl,rfl⟩
    simp
  have cost : routeCost x.regs[2] = 3 + (if x.regs[2] = 0 ∨ x.regs[2] = 2 then 2 else 4) := by
    unfold routeCost; split <;> rfl
  rw [cost]
  refine initial.bind ?_
  rintro y ⟨ip,regs,ram⟩
  have cmd : y.regs[2] = x.regs[2] := by simp [regs]
  rw [← cmd] at ip ⊢
  have branches : Cert (if y.regs[2] = 0 ∨ y.regs[2] = 2 then 2 else 4) y
      (fun z => z.pc = target y.regs[2] ∧ z.regs = y.regs ∧ z.ram = y.ram) := by
    split at ip
    · rename_i big
      have nz : y.regs[2] ≠ 0 := by intro e; rw [e] at big; exact absurd big (by decide)
      simpa only [nz,false_or] using highCmd ip big
    · rename_i small
      have nt : y.regs[2] ≠ 2 := by intro e; rw [e] at small; exact small (by decide)
      simpa only [nt,or_false] using lowCmd ip small
  refine branches.weaken ?_
  rintro z ⟨p,r,m⟩
  refine ⟨p,by simp [r,regs],?_,m.trans ram⟩
  intro j hj ne
  simp at ne
  simp [r,regs,Ne.symm ne.1]

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
