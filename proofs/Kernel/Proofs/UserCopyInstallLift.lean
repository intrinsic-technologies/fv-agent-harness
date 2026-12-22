import Kernel.Proofs.UserCopyParkPhysical
import Kernel.Proofs.UserCopyParkInstall
import Kernel.Proofs.ScheduleRunQueueChoose

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold
open Schedule (ChangeDetail)
open NetRun.DenialVisit (AtCut VisitInvariant QueueCut)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {H : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {start k cost : Nat} {ret : Addr} {u : Option (Fin 16)}
  {v : Fin 16} {V : Resume.Post}

theorem installPlan (carry : ParkInstallCarry H) (cut : AtCut H w e sig b start k x)
    (seen : ∃ t ≤ k, (traceWith e sig b t).cpu.CPL = 3)
    (dev : Assembly.Device w e sig b k x) (reg : RunService.Registration e sig b k x)
    (path : Resume.PlanCost e sig (WithBoundary e sig b (ParkInstallTick e sig (ChangeDetail w e sig v))) cost k x V) :
    Resume.PlanCost e sig (PhysicalTick H w e sig b) cost k x V := by
  have act := cut.actual
  subst x
  have hb := cut.boot
  refine guardedUpdatePlan hb cut.covered dev reg cut.balance
    (carry.calibrated (cut.extra seen)) cut.held path (fun edge step => step.checks hb.1 hb.2.1 edge) ?_
  intro t cov _ edge step
  exact ⟨step.site hb edge,
    fun cal => cal.frame (Nat.le_succ t) (step.2.accounts.mono fun _ hp => .inr (.inl hp)),
    fun old => old.frame step.1.1.2.roles (step.2.accounts.mono fun _ hp => .inl hp),
    carry.update hb cov edge step⟩

variable {base : PlatformState} {j n : Nat}

theorem earlierQueue (keep : KeepsWaiting base x)
    (atBase : traceWith e sig b j = base) (act : traceWith e sig b k = x)
    (time : j ≤ k) (bound : alive x ≤ alive base)
    (suffix : PhysicalPlan VisitInvariant w e sig b (fun l y =>
      ParkLocalNext w e sig b x k 16 l y ∧ QueueCut e sig b l y) k x) :
    ∃ cost, Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) cost k x
      (fun l y => ParkLocalNext w e sig b base j n l y ∧ QueueCut e sig b l y) := by
  obtain ⟨cost,_,plan⟩ := suffix
  refine ⟨cost,plan.history.weaken ?_⟩
  rintro _ _ ⟨_,len,⟨⟨next,ans⟩,inputs⟩,queue⟩
  refine ⟨⟨⟨ParkNext.earlier next bound,ans.restart time (by omega) ?_⟩,inputs⟩,queue⟩
  intro q old _
  rw [act]
  rw [atBase] at old
  exact keep q old

end Kernel.Proofs.Direct.CopyGuard
