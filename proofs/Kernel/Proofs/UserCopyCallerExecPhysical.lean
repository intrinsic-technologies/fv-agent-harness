import Kernel.Proofs.UserCopyCallerCostReplay
import Kernel.Proofs.UserCopyFreshEntry
import Kernel.Proofs.AssemblyExecInputVisit

namespace Kernel.Proofs.Direct.CopyGuard
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem Caller.PlanCost.onTrace {test : Caller.Test} {e : PlatformEnv} {sig : SignalSchedule} {P Q : Check}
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
set_option maxHeartbeats 6000000
caller_cost [
  Kernel.Proofs.Direct.Resume.PlanCost.onTrace => Kernel.Proofs.Direct.CopyGuard.Caller.PlanCost.onTrace
] in
  Kernel.Proofs.Direct.NetRun.DenialVisit.ServiceOrigin.guardPlan
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.PreCheckS.physical

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep costCarry)
open Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k j n t : Nat} {i : Fin 16} {ip : Addr}

variable [Kernel.Proofs.NetworkConfig]

theorem dispatchPhysicalU (entry : PhysicalEntry ServiceVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) :
    ∃ cost, Resume.PlanCost e sig (CopyGuard.PhysicalTick VisitInvariant w e sig b) cost (j+1)
      (traceWith e sig b (j+1)) (fun k a => AtDispatchEntry w e sig b j i ip k a ∧
        Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
        Span e sig (RunService.GuardedCpu w e sig) (j+1) (traceWith e sig b (j+1)) k a) := by
  obtain ⟨cost,_,first⟩ := CopyGuard.entryDriverChecked call
  have hb := entry.here.boot
  have plan := SlotModel.FsRun.FamilyFiles.FstatVisit.ordinaryCallPlanKeep entry.backedVisit.forgetBacking (debugProtection hb)
    first.history fun hit => .inl (.inl hit.1)
  refine ⟨cost,(plan.map (Q := CopyGuard.PhysicalTick VisitInvariant w e sig b)
    fun _ _ _ _ _ step => ⟨step.1,step.2.2⟩).weaken ?_⟩
  rintro k a ⟨path,_,dispatch⟩
  exact ⟨dispatch,path.map (fun _ _ _ _ _ hit => .inl hit.1.1.1),
    path.map (fun _ _ _ _ _ hit => (Prefix.passive (b := b) hb.1 (.inl hit.1)).1)⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
