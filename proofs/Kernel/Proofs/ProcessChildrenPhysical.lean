import Kernel.Proofs.ProcessChildren

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem copyAtIssue : CopyAtIssue := by
  intro w e sig b p j boot cov call _
  have covered := cov.mono (Nat.le_succ j)
  have visit := ProcessBoundary.visit (i := p) boot covered ⟨call.1,call.2.1⟩
  have sim : Refinement.Match e sig b := ProcessBoundary.replay boot
  rw [sim.state covered]
  exact visit.2.user.system.fixed.copy

end Kernel.Proofs.Direct.ProcessFiles
