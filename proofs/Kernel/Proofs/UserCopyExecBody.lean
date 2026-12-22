import Kernel.Proofs.UserCopyCallerCostReplay
import Kernel.Proofs.UserCopyCallerHandler
import Kernel.Proofs.UserCopyPhysical
import Kernel.Proofs.AssemblyExecLiveStop

namespace Kernel.Proofs.Direct.CopyGuard
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem Caller.execTrace {test : Caller.Test} {e : PlatformEnv} {sig : SignalSchedule} {P Q : Check}
    {i n : Nat} {b b₀ : PlatformState} {H R : Resume.Post}
    (path : Caller.PlanCost test e sig P n i b R)
    (atI : traceWith e sig b₀ i = b) (cov : CoveredPrefix e sig b₀ i) (init : H i b)
    (step : ∀ {k a d o}, Edge e sig k a d o → P k a d o →
      traceWith e sig b₀ k = a → CoveredPrefix e sig b₀ k → H k a →
      Q k a d o ∧ H (k+1) d) :
    Caller.PlanCost test e sig Q n i b (fun j c => R j c ∧ traceWith e sig b₀ j = c ∧
      CoveredPrefix e sig b₀ j ∧ H j c) := by
  refine Resume.PlanCost.onTrace path atI cov init ?_
  intro k a d o edge check actual covered state
  obtain ⟨out,next⟩ := step edge check.1 actual covered state
  exact ⟨⟨out,check.2⟩,next⟩

end Kernel.Proofs.Direct.CopyGuard

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
caller_cost [
  Kernel.Proofs.Direct.Resume.PlanCost.onTrace =>
    Kernel.Proofs.Direct.CopyGuard.Caller.execTrace
] in Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecProgress.body

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {k j n : Nat} {i : Fin 16} {Q : Resume.Post}

variable [Kernel.Proofs.NetworkConfig]

theorem ExecProgress.bodyChecked (p : ExecProgress w e sig b k i j a)
    (entry : PhysicalEntry ServiceVisits w e sig b k i) (other : i ≠ 0)
    (active : CopyGuard.Active (traceWith e sig b) i j)
    (plan : Resume.PlanCost e sig (CopyGuard.WithSite e sig i (ExecBodyStep w e sig b i)) n j a
      (fun t d => Q t d ∧ Frame ExecLoadQueueBytes a.cpu.external d.cpu.external)) :
    Resume.PlanCost e sig (CopyGuard.PhysicalTick VisitInvariant w e sig b) n j a
      (fun l f => CopyGuard.Active (traceWith e sig b) i l ∧ Q l f ∧ ExecProgress w e sig b k i l f) := by
  have here := entry.backedVisit.forgetBacking.cut p.physical
  have path := Kernel.Proofs.CopyPlan.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecProgress.body
    (test := CopyGuard.Caller.handler i) (Q := Q) p entry other plan
  exact CopyGuard.onTraceKeep (P := PhysicalTick VisitInvariant w e sig b) path
    here.actual here.covered active (fun tick => tick.priv)

theorem ExecProgress.bodyOther (p : ExecProgress w e sig b k i j a)
    (entry : PhysicalEntry ServiceVisits w e sig b k i) (other : i ≠ 0)
    (plan : CopyGuard.Caller.PlanCost (fun _ _ _ x => CopyGuard.NoEntry x.cpu.RIP)
      e sig (ExecBodyStep w e sig b i) n j a
      (fun t d => Q t d ∧ Frame ExecLoadQueueBytes a.cpu.external d.cpu.external)) :
    Resume.PlanCost e sig (CopyGuard.PhysicalTick VisitInvariant w e sig b) n j a
      (fun l f => Q l f ∧ ExecProgress w e sig b k i l f) := by
  have here := entry.backedVisit.forgetBacking.cut p.physical
  have path := Kernel.Proofs.CopyPlan.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecProgress.body
    (test := fun _ _ _ x => CopyGuard.NoEntry x.cpu.RIP) (Q := Q) p entry other plan
  exact (CopyGuard.offTrace path here.actual here.covered (fun step => step.2)).map
    (fun _ _ _ _ _ step => ⟨step.1.1,step.2⟩)

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
