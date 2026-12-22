import Kernel.Proofs.TrapLandingJournalStub
import Kernel.Proofs.TrapLandingScheduled
import Kernel.Proofs.LoaderBoundaryProtected

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Protection
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.FsRecovery.Form16 (test8)
open Debug.Logged (standard)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

abbrev Block := AvoidCert SlotModel.LoaderBoundary.Protected Debug.Logged.Site

variable {x : View}

theorem low (pc : x.pc = 0x20747c) (sp : x.regs[4] = 0x123ffc8) :
    Block 7 x (fun y => y = savedLow x) := by
  apply AvoidCert.atPc pc
  slot_protected_step (standard ip20747c (fun _ => rfl)) with [sp]
  · slot_guard [sp]
  slot_protected_step (standard ip20747d (fun _ => rfl)) with [sp]
  · slot_guard [sp]
  slot_protected_step (standard ip20747e (fun _ => rfl)) with [sp]
  · slot_guard [sp]
  slot_protected_step (standard ip20747f (fun _ => rfl)) with [sp]
  · slot_guard [sp]
  slot_protected_step (standard ip207480 (fun _ => rfl)) with [sp]
  · slot_guard [sp]
  slot_protected_step (standard ip207481 (fun _ => rfl)) with [sp]
  · slot_guard [sp]
  slot_protected_step (standard ip207482 (fun _ => rfl)) with [sp]
  · slot_guard [sp]
  apply AvoidCert.done
  simp [savedLow,lowStack,View.put]

theorem high (x : View) : Block 10 (savedLow x) (Dispatch x) := by
  unfold savedLow
  slot_protected_step (standard ip207483 (fun _ => rfl)) with []
  · slot_guard []
  slot_protected_step (standard ip207485 (fun _ => rfl)) with []
  · slot_guard []
  slot_protected_step (standard ip207487 (fun _ => rfl)) with []
  · slot_guard []
  slot_protected_step (standard ip207489 (fun _ => rfl)) with []
  · slot_guard []
  slot_protected_step (standard ip20748b (fun _ => rfl)) with []
  · slot_guard []
  slot_protected_step (standard ip20748d (fun _ => rfl)) with []
  · slot_guard []
  slot_protected_step (standard ip20748f (fun _ => rfl)) with []
  · slot_guard []
  slot_protected_step (standard ip207491 (fun _ => rfl)) with []
  · slot_guard []
  slot_protected_step (standard ip207493 (fun _ => rfl)) with []
  refine AvoidCert.call (standard ip207496 (fun _ => rfl)) 0x200d00 0x20749b
    (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard []
  · exact SlotModel.LoaderBoundary.protectedStore (by decide) (by decide) (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,rfl,?_⟩
  · simp
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
  · simp [savedLow,highStack,View.put]

theorem save (pc : x.pc = 0x20747c) (sp : x.regs[4] = 0x123ffc8) :
    Block 17 x (Dispatch x) :=
  (low pc sp).bind (k := 10) fun _ eq => eq.symm ▸ high x

theorem branch (pc : x.pc = 0x207471) (sp : x.regs[4] = 0x123ffc8)
    (user : memLoad x.ram 0x123ffe0 8 = 0x2b) :
    Block 2 x (fun y => y.pc = 0x20747c ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_protected_step (standard ip207471 (fun _ => rfl)) with [test8,sp,user]
  · slot_guard []
  refine AvoidCert.jcc32 (standard ip207476 (fun _ => rfl)) 0x2074a0 0x20747c
    (by decide +kernel) (by decide) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,rfl,rfl⟩
  direct_normalize
  rw [show memLoad x.ram 0x123ffe0#64 8 = 0x2b#8 from user]
  rfl

theorem common (pc : x.pc = 0x207470) (sp : x.regs[4] = 0x123ffc8)
    (user : memLoad x.ram 0x123ffe0 8 = 0x2b) : Block 20 x (Handoff x) := by
  refine AvoidCert.issue (standard ip207470 (fun _ => rfl)) pc trivial (fun _ => .nil) fun _ => ?_
  let y := View.mk (x.pc+1) x.regs (Runtime.setSlice x.flags 10 1 0) x.ram
  have ip : y.pc = 0x207471 := by change x.pc + 1 = _; rw [pc]; rfl
  apply (branch (x := y) ip sp user).bind (k := 17)
  rintro z ⟨entry,regs,ram⟩
  exact (save entry (by rw [regs]; exact sp)).weaken fun _ h =>
    Handoff.ofDispatch h regs ram

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Protection
