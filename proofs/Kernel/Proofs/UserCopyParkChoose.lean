import Kernel.Proofs.UserCopyInstallLift
import Kernel.Proofs.ScheduleRunQueueScan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (ServiceCut VisitInvariant AtCut QueueCut Scanned AnswerFrom Transfer)
open SlotModel.Schedule (roundSlot stateWord AtPop LoadSite)
open SlotModel.SysTransition (slotNum AtSchedule)
open ProcessRun (RoleBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 490000
set_option pp.structureInstances false

open Assembly.Slice (AnswerStop)

structure QueueReloads : Prop where
  landing : ∀ {w e sig b i ret k x start},
    ParkLanding w e sig b i ret k x → AtCut VisitInvariant w e sig b start k x →
    ServiceCut (traceWith e sig b) k → RankedVisitInputs x → QueueCut e sig b k x →
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      ParkLocalNext w e sig b x k 16 l y ∧ QueueCut e sig b l y) k x
  fault : ∀ {w e sig b k x ret start v},
    WaitingScan w e sig b k x none ret → AtCut VisitInvariant w e sig b start k x →
    ServiceCut (traceWith e sig b) k → RankedVisitInputs x →
    (ret = 0x20749b ∨ ret = 0x2071d0) → SlotModel.FaultDispatch.Context w e x →
    LoadSite v x → memLoad x.cpu.external 0x123ff48 64 = ret →
    stateWord x.cpu.external v = 1 → QueueCut e sig b k x →
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      ParkLocalNext w e sig b x k 16 l y ∧ QueueCut e sig b l y) k x

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {u : Option (Fin 16)} {ret : Addr}
  {start k j n first : Nat} {idle : Bool} {v : Fin 16} {base : PlatformState}

theorem chosenQueue (reload : QueueReloads) (p : ParkFacts w e sig b u ret false k x)
    (cut : AtCut VisitInvariant w e sig b start k x)
    (prior : ParkLocal (traceWith e sig b) k x)
    (pick : ParkChoice v ret (view x)) (run : stateWord x.cpu.external v = 1)
    (queue : QueueCut e sig b k x) :
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      ParkLocalNext w e sig b x k 16 l y ∧ QueueCut e sig b l y) k x := by
  rcases p.origin with ⟨source,kernel⟩ | ⟨clear,allowed,ctx⟩
  · obtain ⟨owner,c,pos,raw⟩ :=
      Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.ParkFacts.installQueueTrace p
        kernel (source.imp_right And.right) pick run
    have annot := offTrace raw p.actual p.covered (fun t => t.2)
    have plan := installPlan parkVisitInstallCarry cut p.seen p.common.device p.registered
      ((annot.map (Q := WithBoundary e sig b (ParkInstallTick e sig (Schedule.ChangeDetail w e sig owner)))
        fun _ _ _ _ _ t => ⟨t.1.1,t.2⟩).history)
    refine parkContinue cut p.seen ⟨c,pos,plan.history⟩ ?_
    rintro t z now time ⟨phys,_,journal,_,⟨⟨landing,le,keep⟩,ep,slots⟩,fr⟩
    have log := journal.map (Q := ParkInstallTick e sig (Schedule.ChangeDetail w e sig owner))
      fun _ _ _ _ _ t => t.1
    have roles := log.fold (fun _ d => Frame RoleBytes x.cpu.external d.cpu.external) (.refl _)
      fun _ _ _ _ old _ step => old.trans step.1.1.2.roles
    have moved := prior.frame cut (phys.map fun _ _ _ _ _ t => t.1) landing.selected.ready.core.priv ep (slots 0) roles
    exact earlierQueue keep p.actual now.actual time le
      (reload.landing landing now moved.1 moved.2 (queueInstall queue cut.boot log fr))
  subst u
  obtain ⟨cost,len,raw⟩ := loadTrace (p.scan p.clearOwner) allowed ctx pick run
  have scan := raw.map (Q := WithNoEntry (ParkScanTick w e sig none)) fun _ _ _ _ _ step => ⟨Or.inl step.1,step.2⟩
  have plan := scanQueuePlan prior cut p scan queue
  refine parkContinue cut p.seen ⟨cost,by omega,plan⟩ ?_
  rintro t z now time ⟨⟨⟨move,context,loc,outer,runnable,_⟩,moved⟩,later⟩
  have keep : KeepsWaiting x z :=
    KeepsWaiting.park (move.frame.mono fun _ hp => ParkOutside.idle hp)
  exact earlierQueue keep p.actual now.actual time move.liveBound
    (reload.fault move.state now moved.1 moved.2 allowed context loc outer runnable later)

theorem popAnswerQueue (reload : QueueReloads) (p : ParkFacts w e sig b u ret false k x)
    (cut : AtCut VisitInvariant w e sig b start k x)
    (prior : ParkLocal (traceWith e sig b) k x)
    (atBase : traceWith e sig b j = base) (time : j ≤ k)
    (bound : alive x ≤ alive base) (kept : KeepsWaiting base x)
    (run : stateWord x.cpu.external v = 1) (pop : AtPop idle first ret (slotNum v) (view x))
    (queue : QueueCut e sig b k x) :
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      ParkLocalNext w e sig b base j n l y ∧ QueueCut e sig b l y) k x := by
  have pre := scanQueuePlan prior cut p
    (Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.ParkFacts.popTrace p run pop) queue
  refine parkContinue cut p.seen ⟨_,by omega,pre⟩ ?_
  rintro t z now later ⟨⟨⟨next,le,keep,active,pick⟩,moved⟩,q⟩
  exact earlierQueue (kept.trans keep) atBase now.actual (Nat.le_trans time later)
    (Nat.le_trans le bound) (chosenQueue reload next now moved pick active q)

variable {i : Fin 16}

theorem scanQueue (reload : QueueReloads) (p : ParkFacts w e sig b u 0x2070b2 false k x)
    (cut : AtCut VisitInvariant w e sig b start k x)
    (prior : ParkLocal (traceWith e sig b) k x)
    (entry : AtSchedule (view x)) (old : Transfer (traceWith e sig b) start k)
    (queue : QueueCut e sig b k x) :
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      Scanned w e sig b start l y ∧ ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y) k x := by
  have transfer : ∀ {t z}, AtCut VisitInvariant w e sig b start t z → k ≤ t →
      AnswerFrom (traceWith e sig b) k t z → Transfer (traceWith e sig b) start t := by
    intro t z now time answered q call live
    have known := old q call (fun i lo hi => live i lo (Nat.le_trans hi time))
    have priv : (traceWith e sig b k).cpu.CPL = 0 := by rw [p.actual]; exact p.ready.core.priv
    rw [now.actual]
    refine answered q (known.2 fun use => ?_) fun i lo hi => live i (Nat.le_trans cut.order lo) hi
    exact absurd use.1 (by rw [priv]; decide)
  obtain ⟨d,pos,path⟩ := Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.ParkFacts.firstTrace p entry
  refine parkContinue cut p.seen ⟨d,pos,scanQueuePlan prior cut p path queue⟩ ?_
  rintro t z now time ⟨⟨⟨stop,keep,priv⟩,moved⟩,current⟩
  rcases stop with done | ⟨_,_,facts,limit,run,pop⟩
  · exact ⟨0,.here ⟨⟨done,transfer now time (keep.kernel p.actual priv)⟩,moved,current⟩⟩
  obtain ⟨_,_,tail⟩ := popAnswerQueue reload (n := 16) facts now moved
    p.actual time limit keep run pop current
  refine ⟨_,tail.history.weaken ?_⟩
  rintro r c ⟨span,len,⟨⟨next,ans⟩,inputs⟩,last⟩
  exact ⟨⟨next.scanStop,transfer (now.advanceSeen facts.seen (span.map fun _ _ _ _ _ t => t.1)) (by omega) ans⟩,inputs,last⟩

theorem answerStopQueue (reload : QueueReloads)
    (cut : AtCut VisitInvariant w e sig b start k x)
    (stop : AnswerStop w e sig b start i k x)
    (old : Transfer (traceWith e sig b) start k)
    (svc : ServiceCut (traceWith e sig b) k) (ready : RankedVisitInputs x)
    (queue : QueueCut e sig b k x) :
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      Scanned w e sig b start l y ∧ ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y) k x := by
  obtain ⟨_,p⟩ := stop
  have facts := p.waitingScan.parkFacts (by
    intro v eq
    obtain rfl := Option.some.inj eq
    exact p.reply)
  exact scanQueue reload facts cut ⟨svc,ready⟩ p.atSchedule old queue

end Kernel.Proofs.Direct.CopyGuard
