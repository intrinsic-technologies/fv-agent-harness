import Kernel.Proofs.UserCopyPhysical
import Kernel.Proofs.SysTransitionParkGuarded

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open NetRun.DenialVisit
open NetRun (Ledger Calibrated)
open NetRun.DeferredTx (Retained)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {H : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n : Nat} {V : Resume.Post} {P T : Check}

theorem passivePlan (hb : Booted pin w e b) (cv : CoveredPrefix e sig b j)
    (dev : Assembly.Device w e sig b j (traceWith e sig b j))
    (reg : RunService.Registration e sig b j (traceWith e sig b j))
    (ledger : Ledger w e sig b j) (cal : Calibrated e sig b j (traceWith e sig b j))
    (held : Retained w (traceWith e sig b) (obsWith e sig b) j)
    (path : Resume.PlanCost e sig (WithBoundary e sig b P) n j (traceWith e sig b j) V)
    (check : ∀ {k a c obs}, P k a c obs →
      StrongTick w e sig b k a c obs ∧ RunService.GuardedCpu w e sig k a c obs)
    (effects : ∀ {k}, CoveredPrefix e sig b k →
      Span e sig P j (traceWith e sig b j) k (traceWith e sig b k) →
      Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      P k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      PassiveEffects H w e sig b k) :
    Resume.PlanCost e sig (PhysicalTick H w e sig b) n j (traceWith e sig b j) V := by
  refine (NetRun.DenialVisit.passivePlanKeep hb cv dev reg ledger cal held path ?_ ?_).map
    (fun _ _ _ _ _ step => ⟨step.1,step.2.2⟩)
  · exact fun step => check step.1
  exact fun cov span edge step =>
    effects cov (span.map fun _ _ _ _ _ h => h.1) edge step.1

theorem guardedUpdatePlan (hb : Booted pin w e b) (cv : CoveredPrefix e sig b j)
    (dev : Assembly.Device w e sig b j (traceWith e sig b j))
    (reg : RunService.Registration e sig b j (traceWith e sig b j))
    (ledger : Ledger w e sig b j) (cal : Calibrated e sig b j (traceWith e sig b j))
    (held : Retained w (traceWith e sig b) (obsWith e sig b) j)
    (path : Resume.PlanCost e sig (WithBoundary e sig b T) n j (traceWith e sig b j) V)
    (check : ∀ {k a c obs}, Edge e sig k a c obs → T k a c obs →
      StrongTick w e sig b k a c obs ∧ RunService.GuardedCpu w e sig k a c obs)
    (effects : ∀ {k}, CoveredPrefix e sig b k →
      Span e sig T j (traceWith e sig b j) k (traceWith e sig b k) →
      Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      T k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      GuardedUpdate H w e sig b k) :
    Resume.PlanCost e sig (PhysicalTick H w e sig b) n j (traceWith e sig b j) V := by
  refine (NetRun.DenialVisit.guardedUpdatePlanKeep hb cv dev reg ledger cal held path ?_ ?_).map
    (fun _ _ _ _ _ step => ⟨step.1,step.2.2⟩)
  · exact fun edge step => check edge step.1
  exact fun cov span edge step =>
    effects cov (span.map fun _ _ _ _ _ h => h.1) edge step.1

end Kernel.Proofs.Direct.CopyGuard
