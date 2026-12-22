import Kernel.Proofs.UserCopyPhysicalLift
import Kernel.Proofs.UserCopyScanMark
import Kernel.Proofs.ScheduleRunParkLocal
import Kernel.Proofs.ScheduleRunParkResumePhysical
import Kernel.Proofs.ScheduleRunQueueReloadFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold
open NetRun.DenialVisit (AtCut VisitInvariant QueueCut)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 490000

variable {H : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a : PlatformState} {start k j l m first n cost : Nat} {ret : Addr}
  {u dest : Option (Fin 16)} {idle flag : Bool} {v : Fin 16} {V Z : Resume.Post}

theorem advancePlan (carry : ParkCarry H) (cut : AtCut H w e sig b start k x)
    (seen : ∃ t ≤ k, (traceWith e sig b t).cpu.CPL = 3)
    (dev : Assembly.Device w e sig b k x) (reg : RunService.Registration e sig b k x)
    (path : Resume.PlanCost e sig (WithBoundary e sig b (ParkAdvanceTick v w e sig)) cost k x V) :
    Resume.PlanCost e sig (PhysicalTick H w e sig b) cost k x V := by
  have act := cut.actual
  subst x
  have hb := cut.boot
  refine guardedUpdatePlan hb cut.covered dev reg cut.balance
    (carry.calibrated (cut.extra seen)) cut.held path (fun _ step => step.checks hb.1) ?_
  intro t cov _ edge step
  exact ⟨step.site hb edge,fun cal => cal.frame (Nat.le_succ t) (step.clock hb.1),
    fun old => step.pid hb.1 old,carry.update hb cov edge step⟩

theorem scanPlan (carry : ParkCarry H) (cut : AtCut H w e sig b start k x)
    (seen : ∃ t ≤ k, (traceWith e sig b t).cpu.CPL = 3)
    (dev : Assembly.Device w e sig b k x) (reg : RunService.Registration e sig b k x)
    (path : Resume.PlanCost e sig (WithBoundary e sig b (ParkScanTick w e sig dest)) cost k x V) :
    Resume.PlanCost e sig (PhysicalTick H w e sig b) cost k x V :=
  advancePlan carry cut seen dev reg
    (path.map (Q := WithBoundary e sig b (ParkAdvanceTick 0 w e sig))
      fun _ _ _ _ _ s => ⟨.inl ⟨dest,s.1⟩,s.2⟩)

theorem scanQueuePlan (prior : ParkLocal (traceWith e sig b) k x)
    (cut : AtCut VisitInvariant w e sig b start k x)
    (src : ParkFacts w e sig b u ret flag k x)
    (path : Resume.PlanCost e sig (WithNoEntry (ParkScanTick w e sig dest)) m k x V)
    (queue : QueueCut e sig b k x) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) m k x
      (fun l y => (V l y ∧ ParkLocal (traceWith e sig b) l y) ∧ QueueCut e sig b l y) := by
  have annot := offTrace path src.actual src.covered (fun s => s.2)
  have plan := scanPlan parkVisitCarry cut src.seen src.common.device src.registered
    ((annot.map (Q := WithBoundary e sig b (ParkScanTick w e sig dest))
      fun _ _ _ _ _ t => ⟨t.1.1,t.2⟩).history)
  refine plan.history.weaken ?_
  rintro _ _ ⟨actual,_,journal,_,out⟩
  have log := journal.map (Q := ParkScanTick w e sig dest) fun _ _ _ _ _ t => t.1
  exact ⟨⟨out,prior.scan cut (actual.map fun _ _ _ _ _ t => t.1) src.ready log⟩,
    queueParkScan queue cut.boot log⟩

theorem parkContinue (cut : AtCut H w e sig b start k x)
    (seen : ∃ t ≤ k, (traceWith e sig b t).cpu.CPL = 3)
    (head : PhysicalPlan H w e sig b Z k x)
    (next : ∀ {l y}, AtCut H w e sig b start l y → k ≤ l → Z l y →
      ∃ d, Resume.PlanCost e sig (PhysicalTick H w e sig b) d l y V) :
    PhysicalPlan H w e sig b V k x := by
  obtain ⟨c,pos,path⟩ := head
  suffices ∃ d, Resume.PlanCost e sig (PhysicalTick H w e sig b) (c+d) k x V by
    obtain ⟨d,plan⟩ := this
    exact ⟨_,by omega,plan⟩
  apply Cost.bindVariable path.history
  rintro l y ⟨hist,len,out⟩
  exact next (cut.advanceSeen seen (hist.map fun _ _ _ _ _ t => t.1)) (by omega) out

end Kernel.Proofs.Direct.CopyGuard
