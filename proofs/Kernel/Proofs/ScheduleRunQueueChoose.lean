import Kernel.Proofs.ScheduleRunParkLocalLoad
import Kernel.Proofs.ScheduleRunQueueReload
import Kernel.Proofs.ScheduleRunQueueReloadInstall
import Kernel.Proofs.ScheduleRunQueueReloadFrame
import Kernel.Proofs.UserFaultQueueLoad

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (ServiceCut VisitInvariant AtCut PhysicalTick PhysicalPlan QueueCut)
open SlotModel.Schedule (roundSlot stateWord AtPop)
open SlotModel.SysTransition (slotNum)
open ProcessRun (RoleBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 490000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {u : Option (Fin 16)} {ret : Addr}
  {start k j n first : Nat} {idle : Bool} {v : Fin 16} {base : PlatformState}

theorem KeepsWaiting.earlierQueue (keep : KeepsWaiting base x)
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

theorem ParkFacts.chosenQueue (p : ParkFacts w e sig b u ret false k x)
    (cut : AtCut VisitInvariant w e sig b start k x)
    (prior : ParkLocal (traceWith e sig b) k x)
    (pick : ParkChoice v ret (view x)) (run : stateWord x.cpu.external v = 1)
    (queue : QueueCut e sig b k x) :
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      ParkLocalNext w e sig b x k 16 l y ∧ QueueCut e sig b l y) k x := by
  rcases p.origin with ⟨source,kernel⟩ | ⟨clear,allowed,ctx⟩
  · obtain ⟨owner,c,pos,raw⟩ := p.installQueueTrace kernel (source.imp_right And.right) pick run
    have plan := parkVisitInstallCarry.plan cut p.seen p.common.device p.registered raw.history
    refine parkContinue cut p.seen ⟨c,pos,plan.history⟩ ?_
    rintro t z now time ⟨phys,_,log,_,⟨⟨landing,le,keep⟩,ep,slots⟩,fr⟩
    have roles := log.fold (fun _ d => Frame RoleBytes x.cpu.external d.cpu.external) (.refl _)
      fun _ _ _ _ old _ step => old.trans step.1.1.2.roles
    have moved := prior.frame cut phys landing.selected.ready.core.priv ep (slots 0) roles
    exact keep.earlierQueue p.actual now.actual time le
      (landing.rankedQueue now moved.1 moved.2 (queueInstall queue cut.boot log fr))
  subst u
  obtain ⟨cost,len,raw⟩ := (p.scan p.clearOwner).loadTrace allowed ctx pick run
  have scan := raw.map (Q := ParkScanTick w e sig none) fun _ _ _ _ _ step => Or.inl step
  have plan := prior.scanQueuePlan cut p scan queue
  refine parkContinue cut p.seen ⟨cost,by omega,plan⟩ ?_
  rintro t z now time ⟨⟨⟨move,context,loc,outer,runnable,_⟩,moved⟩,later⟩
  have keep : KeepsWaiting x z :=
    KeepsWaiting.park (move.frame.mono fun _ hp => ParkOutside.idle hp)
  exact keep.earlierQueue p.actual now.actual time move.liveBound
    (move.state.faultLoadQueue now moved.1 moved.2 allowed context loc outer runnable later)

theorem ParkFacts.popAnswerQueue (p : ParkFacts w e sig b u ret false k x)
    (cut : AtCut VisitInvariant w e sig b start k x)
    (prior : ParkLocal (traceWith e sig b) k x)
    (atBase : traceWith e sig b j = base) (time : j ≤ k)
    (bound : alive x ≤ alive base) (kept : KeepsWaiting base x)
    (run : stateWord x.cpu.external v = 1) (pop : AtPop idle first ret (slotNum v) (view x))
    (queue : QueueCut e sig b k x) :
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      ParkLocalNext w e sig b base j n l y ∧ QueueCut e sig b l y) k x := by
  have pre := prior.scanQueuePlan cut p (p.popTrace run pop) queue
  refine parkContinue cut p.seen ⟨_,by omega,pre⟩ ?_
  rintro t z now later ⟨⟨⟨next,le,keep,active,pick⟩,moved⟩,q⟩
  exact (kept.trans keep).earlierQueue atBase now.actual (Nat.le_trans time later)
    (Nat.le_trans le bound) (next.chosenQueue now moved pick active q)

end Kernel.Proofs.Direct.RunGuardCold
