import Kernel.Proofs.FamilyExecCommitDispatch

namespace Kernel.Proofs.Direct.SlotModel
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule RoleLoader.ip201722
slot_rule RoleLoader.ip201729
slot_rule RoleLoader.ip20172c
slot_rule RoleLoader.ip20172e
slot_rule RoleLoader.ip201735
slot_rule RoleLoader.ip201739
slot_rule RoleLoader.ip201740
slot_rule RoleLoader.ip201747
slot_rule RoleLoader.ip20174a
slot_rule RoleLoader.ip20174c
slot_rule RoleLoader.ip20174f
slot_rule RoleLoader.ip201752
slot_rule RoleLoader.ip201757
slot_rule RoleLoader.ip20175e
slot_rule RoleLoader.ip201761
end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert)
open Direct.RoleLoader (StackRegs StackCall MapLoop stackPage stack_next stack_branch stack_exit)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {x y : View} {i : Fin 16} {j : Nat}

theorem execFirstPageBack (pc : x.pc = 0x201722) (ok : x.regs[0] = 0)
    (regs : StackRegs i 0x123fe40 x) (base : x.regs[14] = stackPage 0) :
    PhysicalJournal.Cert 6 x (fun y => MapLoop i 0x123fe40 1 y ∧
      y.ram = memStore x.ram 0x123fe60 (stackPage 0)) := by
  have addr : x.regs[14] = 0x103ef0000#64 := base
  have bp : x.regs[5] = 0x123fe90 := regs.bp
  have br (f : Bool) : condHolds 5#4 (testSpec f 0#64 0#64) = false := by
    cases f <;> rfl
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201722 rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201729 rfl unchanged rfl) with [ok]
  refine AvoidCert.jcc (markOther _ _ SlotModel.RoleLoader.ip20172c rfl unchanged rfl)
    0x2017a7 0x20172e (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  split
  case isTrue hz =>
    have no : condHolds 5#4 (testSpec _ 0#64 0#64) = true := hz
    rw [br] at no
    contradiction
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip20172e rfl unchanged rfl) with [addr]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201735 rfl unchanged rfl) with [addr,bp]
  · slot_guard [bp]
  · exact PhysicalJournal.above (by decide) (by decide)
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201739 rfl unchanged rfl) with [addr]
  apply AvoidCert.done
  exact ⟨⟨⟨by simpa using regs.sp,by simpa using regs.bp,by simpa using regs.bx⟩,
    rfl,by simp [stackPage],by simp⟩,rfl⟩

theorem execNextPageCall (h : MapLoop i 0x123fe40 j x) (hj : j < 256) :
    PhysicalJournal.Cert 6 x (fun y => StackCall i 0x123fe40 j 0x201757 y ∧
      y.regs[13] = stackPage j ∧ y.regs[14] = 0x103feefff ∧
      y.ram = memStore x.ram 0x123fe48 0x201757#64) := by
  have sp : x.regs[4] = 0x123fe50 := h.sp
  have br : condHolds 7#4 (cmpSpec (stackPage j + 0xfffffffffffff000#64)
    0x103feefff#64) = false := stack_branch hj
  apply AvoidCert.atPc h.pc
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201740 rfl unchanged rfl) with [h.cursor]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201747 rfl unchanged rfl) with [h.limit]
  refine AvoidCert.jcc (markOther _ _ SlotModel.RoleLoader.ip20174a rfl unchanged rfl)
    0x201768 0x20174c (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  split
  case isTrue hz =>
    exact absurd (br.symm.trans hz) (by decide)
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip20174c rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip20174f rfl unchanged rfl) with []
  refine AvoidCert.call (markOther _ _ SlotModel.RoleLoader.ip201752 rfl unchanged rfl)
    0x2053e0 0x201757 (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · rw [sp]
    exact PhysicalJournal.above (by decide) (by decide)
  apply AvoidCert.done
  exact ⟨⟨rfl,by simp [sp],by simpa using h.bp,by simpa using h.bx,
    by simpa using h.bx,by simpa using h.cursor,by simp [sp,word64_at]⟩,
    by simpa using h.cursor,by simpa using h.limit,by simp [sp]⟩

theorem execPageBack (pc : x.pc = 0x201757) (ok : x.regs[0] = 0)
    (regs : StackRegs i 0x123fe40 x) (cursor : x.regs[13] = stackPage j)
    (limit : x.regs[14] = 0x103feefff) :
    PhysicalJournal.Cert 3 x (fun y => MapLoop i 0x123fe40 (j+1) y ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201757 rfl unchanged rfl)
    with [cursor,stack_next]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip20175e rfl unchanged rfl) with [ok]
  refine AvoidCert.jcc (markOther _ _ SlotModel.RoleLoader.ip201761 rfl unchanged rfl)
    0x201740 0x201763 (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  apply AvoidCert.done
  exact ⟨⟨⟨by simpa using regs.sp,by simpa using regs.bp,by simpa using regs.bx⟩,
    rfl,by simp,by simpa using limit⟩,rfl⟩

theorem execPageExit (h : MapLoop i 0x123fe40 256 x) :
    PhysicalJournal.Cert 3 x (fun y => y.pc = 0x201768 ∧ StackRegs i 0x123fe40 y ∧
      y.ram = x.ram) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201740 rfl unchanged rfl) with [h.cursor]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201747 rfl unchanged rfl) with [h.limit]
  refine AvoidCert.jcc (markOther _ _ SlotModel.RoleLoader.ip20174a rfl unchanged rfl)
    0x201768 0x20174c (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  apply AvoidCert.done
  refine ⟨?_,⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.bx⟩,rfl⟩
  exact ite_eq_left (e := (0x20174c : Addr)) stack_exit

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
