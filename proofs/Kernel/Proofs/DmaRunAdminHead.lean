import Kernel.Proofs.ServiceTailStage

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open scoped Service
open Service.Shadow (Upon)
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192

variable {cfg : Ena.Config} {m : Ram}

theorem one_advances (s : Kernel.Proofs.Checked.Ena.Step cfg m) (input : Ena.Input) (aq acq depth cd : Nat) :
    Upon (fun t => t.nic.adminHead = s.nic.adminHead + 1)
      (adminOne input aq acq depth cd s) := by
  simp only [adminOne]
  apply Upon.checked
  intro _
  apply Upon.input
  intro _ _
  apply Upon.some
  rfl

theorem notify_growth (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (tail : Nat) :
    let t := adminNotify i s tail
    t = s ∨ s.nic.adminHead < t.nic.adminHead := by
  simp only [adminNotify,Id.run,pure]
  split
  · exact .inl rfl
  split
  · exact .inl rfl
  split
  · refine Upon.loop (P := fun t : Kernel.Proofs.Checked.Ena.Step cfg m =>
      t = s ∨ s.nic.adminHead < t.nic.adminHead) ?_ (.inl rfl) _
    intro t before
    apply (one_advances t i _ _ _ _).mono
    intro u next
    right
    rw [next]
    rcases before with rfl | earlier
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt earlier
  · exact .inl rfl

end Kernel.Proofs.Direct.DmaRun
