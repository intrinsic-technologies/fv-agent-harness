import Kernel.Proofs.RunGuardPhysicalRankLocal
import Kernel.Proofs.ScheduleRunQueueReloadSurvivor
import Kernel.Proofs.ScheduleRunQueueReloadFrame
import Kernel.Proofs.RunGuardPhysicalFaultQueueFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (AtCut PhysicalPlan VisitInvariant ServiceCut QueueCut)
open Assembly.Slice (UserResources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 480000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k : Nat} {i v : Fin 16} {ret : Addr}

theorem AnswerRestore.rankedQueueKept (p : AnswerRestore w e sig b i ret k x)
    (res : UserResources w x) (ready : RankedVisitInputs x) :
    RankedVisitPlan w e sig (ReloadResult w e sig b x k) k x := by
  obtain ⟨fuel,eq⟩ : ∃ f, alive x = f := ⟨_,rfl⟩
  induction fuel using Nat.strongRecOn generalizing i ret k x with
  | ind fuel ih =>
    rcases p.reply.check with ok | ⟨_,bad⟩
    · exact ⟨153,by decide,p.validQueueKept res ok ready⟩
    obtain ⟨_,pos,plan⟩ := p.reclaimEndpoint res bad
    apply rankedVisitAfter plan pos
    rintro t z ⟨h,reclaimed⟩
    have full := p.edges.trans (h.pick.checked.map (Q := RunEdge w e sig)
      fun _ _ _ _ _ hit => hit.1.step)
    obtain ⟨total,positive,scan⟩ := ScanLog.scanDecision h.pick p.boot
    apply rankedVisitAfter (scan.history.map (Q := RankedKnown w e sig)
      fun _ _ _ _ _ hit => RankedKnown.scan hit) positive
    rintro l c ⟨span,_,d⟩
    obtain ⟨ep,slots⟩ := ParkEndpoint.kernel p.boot.1 (restoreDma p.boot h.pick.actual) span
    have first : ReloadKeep x z := ⟨⟨reclaimed,h.pick.serviceSaved⟩,h.pick.queueFrame⟩
    have prior : ReloadKeep x c := first.trans ⟨⟨ep,(slots 0).saved⟩,queueKernelFrame span⟩
    rcases d.survivor p.boot full with ⟨empty,none⟩ | ⟨v,s⟩
    · refine ⟨10,by decide,((ScanLog.enterPoll empty none).history.map (Q := RankedKnown w e sig)
        fun _ _ _ _ _ step => RankedKnown.scan step).weaken ?_⟩
      rintro _ _ ⟨log,last,_,vac,poll⟩
      obtain ⟨final,allSlots⟩ := ParkEndpoint.kernel p.boot.1 empty.ready.dma log
      refine ⟨⟨.inl (.inr ⟨vac.ready.core.priv,poll.pc,.inl (.inr ⟨vac,poll⟩)⟩),?_⟩,
        prior.trans ⟨⟨final,(allSlots 0).saved⟩,queueKernelFrame log⟩⟩
      intro q old live
      obtain ⟨_,act,_⟩ := p.edges.traced (b₀ := b) rfl covered_zero
      rw [act] at old
      have time := h.pick.elapsed
      have elapsed := d.elapsed
      have still := d.waitingAt old (live l (by omega) (by omega))
      exact ((empty.empty q).2 still.1).elim
    apply s.smallerQueueKept p h prior (ready.after prior.endpoint)
    intro j y lt landing atY
    apply landing.returnQueueKept atY
    intro restart resources
    exact ih (alive y) (by omega) (i := v) (ret := 0x2071d0) (k := j) (x := y)
      restart resources atY rfl

theorem ParkLanding.rankedQueueKept (p : ParkLanding w e sig b v ret k x)
    (ready : RankedVisitInputs x) :
    RankedVisitPlan w e sig (ReloadResult w e sig b x k) k x :=
  p.returnQueueKept ready fun restore res => restore.rankedQueueKept res ready

variable {start : Nat}

theorem RankedVisitPlan.queueResult (path : RankedVisitPlan w e sig (ReloadResult w e sig b x k) k x)
    (cut : AtCut VisitInvariant w e sig b start k x)
    (svc : ServiceCut (traceWith e sig b) k) (ready : RankedVisitInputs x)
    (seen : ∃ t ≤ k, (traceWith e sig b t).cpu.CPL = 3)
    (common : Assembly.Commons w e sig b k x) (reg : RunService.Registration e sig b k x)
    (queue : QueueCut e sig b k x) :
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      ParkLocalNext w e sig b x k 16 l y ∧ QueueCut e sig b l y) k x := by
  obtain ⟨n,pos,typed⟩ := path
  have plan := RankedKnown.plan cut seen common.device reg common.roles typed.history
  refine ⟨n,pos,plan.history.weaken ?_⟩
  rintro l y ⟨phys,_,raw,_,answer,keep⟩
  have roles := ServiceRoles.ranked cut.boot.1 raw
  refine ⟨⟨answer,roles.service svc cut.actual cut.covered phys (fun step => step.priv)
    (fun _ => keep.saved) (ParkNext.serviceAway answer.1),ready.after keep.endpoint⟩,?_⟩
  have cpu := raw.map (Q := RunService.GuardedCpu w e sig) fun _ _ _ _ edge step =>
    (step.tick.checks (b := b) cut.boot.1 cut.boot.2.1 edge).2
  exact queue.quiet cut.boot cpu (fun s => s.toQuietCpu)
    (Frame.mono keep.queue fun _ hp => .inl hp) (Frame.mono keep.queue fun _ hp => .inr hp)

theorem ParkLanding.rankedQueue (p : ParkLanding w e sig b i ret k x)
    (cut : AtCut VisitInvariant w e sig b start k x)
    (svc : ServiceCut (traceWith e sig b) k) (ready : RankedVisitInputs x)
    (queue : QueueCut e sig b k x) :
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      ParkLocalNext w e sig b x k 16 l y ∧ QueueCut e sig b l y) k x :=
  (p.rankedQueueKept ready).queueResult cut svc ready p.seen p.common p.registered queue

end Kernel.Proofs.Direct.RunGuardCold
