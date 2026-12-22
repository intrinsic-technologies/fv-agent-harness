import Kernel.Proofs.UserCopyPhysicalLift
import Kernel.Proofs.UserCopyNoPlan
import Kernel.Proofs.ScheduleRunQueueReload

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold
open NetRun.DenialVisit (AtCut VisitInvariant ServiceCut QueueCut)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 480000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x : PlatformState} {start j k n : Nat} {V : Resume.Post}

theorem rankedPlan (cut : AtCut VisitInvariant w e sig b start j a)
    (seen : ∃ t ≤ j, (traceWith e sig b t).cpu.CPL = 3)
    (dev : Assembly.Device w e sig b j a) (reg : RunService.Registration e sig b j a)
    (roles : ProcessRun.Roles (traceWith e sig b) j)
    (path : Resume.PlanCost e sig (WithBoundary e sig b (RankedKnown w e sig)) n j a V) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) n j a V := by
  have act := cut.actual
  subst a
  have hb := cut.boot
  refine guardedUpdatePlan hb cut.covered dev reg cut.balance (cut.extra seen).calibrated
    cut.held path (fun edge step => step.tick.checks hb.1 hb.2.1 edge) ?_
  intro t cov history edge step
  have priorSpan := history.map (Q := RankedTick w e sig) fun _ _ _ _ _ s => s.tick
  have fr := step.tick.frame hb.1
  exact ⟨step.tick.site hb edge,
    fun cal => cal.frame (Nat.le_succ t) (fr.accounts.mono fun _ hp => .inr (.inl hp)),
    fr.pid (rankedRoles priorSpan hb.1 rfl cut.covered roles) (step.occupied.parents rfl rfl cov),
    step.update cut dev reg priorSpan edge⟩

theorem rankedQueueResult
    (path : ∃ n, 0 < n ∧ NoPlan e sig (RankedKnown w e sig) n k x (ReloadResult w e sig b x k))
    (cut : AtCut VisitInvariant w e sig b start k x)
    (svc : ServiceCut (traceWith e sig b) k) (ready : RankedVisitInputs x)
    (seen : ∃ t ≤ k, (traceWith e sig b t).cpu.CPL = 3)
    (common : Assembly.Commons w e sig b k x) (reg : RunService.Registration e sig b k x)
    (queue : QueueCut e sig b k x) :
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      ParkLocalNext w e sig b x k 16 l y ∧ QueueCut e sig b l y) k x := by
  obtain ⟨n,pos,typed⟩ := path
  have annot := offTrace typed cut.actual cut.covered (fun s => s.2)
  have plan := rankedPlan cut seen common.device reg common.roles
    ((annot.map (Q := WithBoundary e sig b (RankedKnown w e sig))
      fun _ _ _ _ _ t => ⟨t.1.1,t.2⟩).history)
  refine ⟨n,pos,plan.history.weaken ?_⟩
  rintro l y ⟨actual,_,journal,_,answer,keep⟩
  have raw := journal.map (Q := RankedKnown w e sig) fun _ _ _ _ _ t => t.1
  have roles := ServiceRoles.ranked cut.boot.1 raw
  refine ⟨⟨answer,roles.service svc cut.actual cut.covered actual (fun step => step.1.priv)
    (fun _ => keep.saved) (ParkNext.serviceAway answer.1),ready.after keep.endpoint⟩,?_⟩
  have cpu := raw.map (Q := RunService.GuardedCpu w e sig) fun _ _ _ _ edge step =>
    (step.tick.checks (b := b) cut.boot.1 cut.boot.2.1 edge).2
  exact queue.quiet cut.boot cpu (fun s => s.toQuietCpu)
    (Frame.mono keep.queue fun _ hp => .inl hp) (Frame.mono keep.queue fun _ hp => .inr hp)

end Kernel.Proofs.Direct.CopyGuard
