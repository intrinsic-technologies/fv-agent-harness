import Kernel.Proofs.UserCopyNoEntryQueue
import Kernel.Proofs.VisitExitGroupTail

namespace Kernel.Proofs.Direct.CopyGuard
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem NoPlan.onTrace {e : PlatformEnv} {sig : SignalSchedule} {P Q : Check}
    {i n : Nat} {b b₀ : PlatformState} {H R : Resume.Post}
    (path : NoPlan e sig P n i b R)
    (atI : traceWith e sig b₀ i = b) (cov : CoveredPrefix e sig b₀ i) (init : H i b)
    (step : ∀ {k a d o}, Edge e sig k a d o → P k a d o →
      traceWith e sig b₀ k = a → CoveredPrefix e sig b₀ k → H k a →
      Q k a d o ∧ H (k+1) d) :
    NoPlan e sig Q n i b (fun j c => R j c ∧ traceWith e sig b₀ j = c ∧
      CoveredPrefix e sig b₀ j ∧ H j c) := by
  refine Resume.PlanCost.onTrace path atI cov init ?_
  intro k a d o edge check actual covered state
  obtain ⟨out,next⟩ := step edge check.1 actual covered state
  exact ⟨⟨out,check.2⟩,next⟩

theorem NoPlan.bindPositive {e : PlatformEnv} {sig : SignalSchedule} {P : Check} {R S : Resume.Post}
    {cnt start : Nat} {x0 : PlatformState}
    (p : NoPlan e sig P cnt start x0 R)
    (next : ∀ {j y}, R j y → ∃ m, 0 < m ∧ NoPlan e sig P m j y S) :
    ∃ m, 0 < m ∧ NoPlan e sig P (cnt+m) start x0 S :=
  SlotModel.ProcessExit.bindPositive p next

copy_row_replay [
  Kernel.Proofs.Direct.Resume.PlanCost.onTrace => Kernel.Proofs.Direct.CopyGuard.NoPlan.onTrace
] in
  Kernel.Proofs.Direct.NetRun.DenialVisit.ServiceOrigin.guardPlan
  Kernel.Proofs.Direct.NetRun.DenialVisit.ServiceOrigin.leaves
  Kernel.Proofs.Direct.SlotModel.ProcessExit.VisitExitGroup.reapPlanOrigin

end Kernel.Proofs.Direct.CopyGuard
