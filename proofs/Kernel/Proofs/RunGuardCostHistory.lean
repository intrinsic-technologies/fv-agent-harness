import Kernel.Proofs.RunGuardCost

namespace Kernel.Proofs.Direct.RunGuardCold.Cost
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Resume

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {e : PlatformEnv} {sig : SignalSchedule} {P Q T : Check}
  {R : Post} {S : Nat → Post} {i n : Nat} {x : PlatformState}

theorem bindIndexed (p : PlanCost e sig P n i x R)
    (next : ∀ {j y}, R j y → ∃ m, PlanCost e sig P m j y (S m)) :
    ∃ m, PlanCost e sig P (n+m) i x (S m) := by
  rcases choose p with closed | ⟨_,_,out,first⟩
  · exact ⟨0,closed.weaken fun f => f.elim⟩
  obtain ⟨m,tail⟩ := next out
  exact ⟨m,append first tail⟩

end Kernel.Proofs.Direct.RunGuardCold.Cost
