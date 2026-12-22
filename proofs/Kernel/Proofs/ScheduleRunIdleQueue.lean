import Kernel.Proofs.AssemblyQueueCut
import Kernel.Proofs.RunServiceExit
import Kernel.Proofs.RunGuardPhysicalIdleVisit
import Kernel.Proofs.RunGuardPhysicalScanLocal
import Kernel.Proofs.ScheduleRunParkLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (AtCut PhysicalPlan VisitInvariant QueueCut)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat}

theorem IdleQueue.through {x y : PlatformState} {j : Nat} {K : Check}
    (queue : QueueCut e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig K k x j y)
    (quiet : ∀ {l a c o}, K l a c o → RunService.QuietCpu e sig l a c o)
    (frame : ∀ {l a c o}, K l a c o → Frame ScanLog.kept a.cpu.external c.cpu.external) :
    QueueCut e sig b j y := by
  have fr := path.fold (fun _ z => Frame ScanLog.kept x.cpu.external z.cpu.external) (.refl _)
    fun _ _ _ _ prev _ step => prev.trans (frame step)
  refine queue.quiet hb path quiet (fr.mono ?_) (fr.mono ?_)
  · intro p hp
    have := hp.range
    right
    omega
  · intro p hp
    right
    unfold EgressRun.TxIndices Window at hp
    omega

theorem emptyIdleQueue (cut : AtCut VisitInvariant w e sig b k k (traceWith e sig b k))
    (prior : ParkLocal (traceWith e sig b) k (traceWith e sig b k))
    (h : EmptyPoll w e sig b k (traceWith e sig b k))
    (queue : QueueCut e sig b k (traceWith e sig b k)) :
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      EmptyPoll w e sig b l y ∧ ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y)
      k (traceWith e sig b k) := by
  have seen := ScanLog.seenVacant h
  have origin := cut.parkedOrigin seen fun i => (h.1.empty i).2
  obtain ⟨vacant,ret,poll⟩ := h
  have hb := cut.boot
  have plan := ScanLog.trapPoll vacant poll
  refine ⟨_,?_,(origin.guardPlan hb cut.covered cut.balance (cut.extra seen).calibrated
    cut.held plan.history (fun _ step => step.checks hb.1) ?_).weaken ?_⟩
  · omega
  · intro t _ _ edge step
    have trap := step.control.1.1.1.1
    exact ScanLog.vacantUpdate hb edge (step.checks hb.1) trap.priv.2
      step.control.1.1.1.2.2 step.control.2 step.rx
      (step.rows fun _ hp => ScanLog.row hp).actual (parkTrapGuard hb rfl edge trap)
  rintro l y ⟨log,_,still,again⟩
  have q := IdleQueue.through queue hb log (fun s => .trap s.control.1.1.1.1)
    (fun s => s.control.1.1.1.2.2)
  obtain ⟨ep,svc⟩ := parkScanEnd hb cut.actual cut.covered prior.1
    (log.map (Q := ParkScanTick w e sig none) fun _ _ _ _ _ s => .inl s)
  exact ⟨⟨still,ret,again⟩,⟨svc,prior.2.after ep⟩,q⟩

theorem rejectedIdleQueue (cut : AtCut VisitInvariant w e sig b k k (traceWith e sig b k))
    (prior : ParkLocal (traceWith e sig b) k (traceWith e sig b k))
    (h : RejectedPoll w e sig b k (traceWith e sig b k))
    (queue : QueueCut e sig b k (traceWith e sig b k)) :
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      RejectedPoll w e sig b l y ∧ ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y)
      k (traceWith e sig b k) := by
  have seen := ScanLog.seenRejected h
  have origin := cut.parkedOrigin seen fun i => (h.1.empty i).2
  have hb := cut.boot
  have plan := ScanLog.kernelPoll h.1 h.2
  refine ⟨_,?_,(origin.guardPlan hb cut.covered cut.balance (cut.extra seen).calibrated
    cut.held plan.history (fun _ step => step.checks hb.1) ?_).weaken ?_⟩
  · omega
  · intro t _ _ edge step
    exact ScanLog.vacantUpdate hb edge (step.checks hb.1) step.kernel.priv.2
      step.frame step.skip step.rx
      (step.rows fun _ hp => ScanLog.row hp).actual (NetRun.kernel_guard hb rfl edge step.kernel)
  rintro l y ⟨log,_,again⟩
  have q := IdleQueue.through queue hb log (fun s => .kernel s.kernel) (fun s => s.frame)
  obtain ⟨ep,slots⟩ := ParkEndpoint.kernel hb.1 h.1.ready.dma log
  have roles := log.fold (fun _ z => ServiceRoles (traceWith e sig b k) z) (.refl _)
    fun _ _ _ _ old _ step => old.trans (.frame (step.frame.mono fun _ hp => .inl (.inl hp)))
  exact ⟨again,⟨roles.kernel prior.1 cut.actual cut.covered log (fun s => s.kernel.priv.2)
    (slots 0).saved,prior.2.after ep⟩,q⟩

end Kernel.Proofs.Direct.RunGuardCold
