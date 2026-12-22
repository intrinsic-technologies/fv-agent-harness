import Kernel.Proofs.UserCopyParkPhysical
import Kernel.Proofs.UserCopyParkWake
import Kernel.Proofs.UserCopyParkDispatch
import Kernel.Proofs.ScheduleRunQueueStart
import Kernel.Proofs.ScheduleRunQueueWake

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

copy_scan_replay Kernel.Proofs.CopyScan [] in
  Kernel.Proofs.Direct.RunGuardCold.ParkFacts.afterCheckScan

namespace Kernel.Proofs.Direct.CopyGuard
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold
open NetRun.DenialVisit (AtCut VisitInvariant QueueCut ServiceCut WaitSlotAt queueStartDriver queueStartIndices)
open SlotModel.Schedule (roundSlot retryWrite retryCheckCost)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false

variable {H : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a : PlatformState} {u : Option (Fin 16)} {ret : Addr}
  {start k j l m first n : Nat} {idle flag : Bool}

theorem dispatchQueuePlan (prior : ServiceCut (traceWith e sig b) k)
    (pe : ParkEntry w e sig b u ret idle first n flag k x)
    (cut : AtCut H w e sig b start k x) (carry : ParkCarry H)
    (queue : QueueCut e sig b k x) :
    PhysicalPlan H w e sig b (fun j a =>
      Active (traceWith e sig b) (roundSlot first n) j ∧
      ParkHandler w e sig b u ret idle first n flag k x j a ∧
      WaitSlotAt (roundSlot first n) a ∧
      (roundSlot first n = 0 →
        (procWord (roundSlot first n) x.cpu.external 14).toNat ∈ [0,1,2,3,30] →
        Transport.blockedRetry FsRun.lm pin (traceWith e sig b) j) ∧
      QueueCut e sig b j a) k x := by
  obtain ⟨d,pos,path⟩ := handlerCutTrace pe
  have scan := path.map (Q := WithBoundary e sig b (ParkScanTick w e sig none))
    fun _ _ _ _ _ s => ⟨parkDispatchScan s.1,s.2⟩
  refine ⟨d,by omega,(scanPlan carry cut pe.facts.seen pe.facts.common.device
    pe.facts.registered scan).weaken ?_⟩
  rintro j a ⟨active,_,h,dispatch⟩
  refine ⟨active,h,prior.waitAt h,h.serviceAt dispatch (pe.serviceOrigin prior.wait),
    queue.quiet cut.boot h.dispatch
    (fun hit => RunService.QuietCpu.trap hit.1.1.1) ?_ ?_⟩
  · exact h.outside.mono fun _ hp => ParkOutside.dispatch idle (queueStartDriver hp)
  · exact h.outside.mono fun _ hp => ParkOutside.dispatch idle (queueStartIndices hp)

theorem advanceQueueCut
    (p : ParkHandler w e sig b u ret idle first n flag k x j a)
    (cut : AtCut VisitInvariant w e sig b start l y)
    (prior : ParkLocal (traceWith e sig b) l y)
    (prev : ParkPrefix first n x.cpu.external)
    (out : ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
      j a m l y)
    (queue : QueueCut e sig b l y) :
    PhysicalPlan VisitInvariant w e sig b (fun t c =>
      (WaitingCut w e sig b x n t c ∧ ParkLocal (traceWith e sig b) t c) ∧
        QueueCut e sig b t c) l y := by
  have firstPlan := scanQueuePlan prior cut out.facts
    (Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.ParkHandler.restoreTrace p prev out) queue
  refine parkContinue cut out.facts.seen ⟨if flag then 15 else 2,by split <;> decide,firstPlan⟩ ?_
  rintro t c now _ ⟨⟨⟨_,_,done,facts,bound,before,wait⟩,atRestore⟩,qRestore⟩
  have check := Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.ParkFacts.checkWakeTrace
    facts done.cursor done.pc done.sp
  have annot := offTrace check facts.actual facts.covered (fun s => s.2)
  have plan := advancePlan parkVisitCarry now facts.seen facts.common.device facts.registered
    ((annot.map (Q := WithBoundary e sig b (ParkAdvanceTick (roundSlot first n) w e sig))
      fun _ _ _ _ _ s => ⟨s.1.1,s.2⟩).history)
  suffices ∃ d, Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b)
      ((retryCheckCost c.cpu.external (roundSlot first n) +
        if retryWrite c.cpu.external (roundSlot first n) c.cpu.GPR[0] then 2 else 0) + d)
      t c (fun s z => (WaitingCut w e sig b x n s z ∧ ParkLocal (traceWith e sig b) s z) ∧
        QueueCut e sig b s z) by
    obtain ⟨_,tail⟩ := this
    exact ⟨_,tail⟩
  apply Cost.bindVariable plan.history
  rintro q d ⟨checked,_,journal,_,hc,fr,hit⟩
  have path := checked.map (Q := NetRun.DenialVisit.PhysicalTick VisitInvariant w e sig b)
    fun _ _ _ _ _ s => s.1
  have log := journal.map (Q := ParkAdvanceTick (roundSlot first n) w e sig)
    fun _ _ _ _ _ s => s.1
  have atWake := atRestore.checkedWake now path hc.ready.core.priv log fr
  have wakeFr := queueWakeFrame fr
  have qWake := qRestore.quiet cut.boot log
    (fun s => (ParkAdvanceTick.checks (b := b) s cut.boot.1).2.toQuietCpu)
    (Frame.mono wakeFr fun _ hp => .inl hp) (Frame.mono wakeFr fun _ hp => .inr hp)
  obtain ⟨_,_,last⟩ :=
    Kernel.Proofs.CopyScan.Kernel.Proofs.Direct.RunGuardCold.ParkFacts.afterCheckScan hc
      (p.keepsWaiting out done fr) bound p.entry.lt before wait fr hit
  exact ⟨_,scanQueuePlan atWake (now.advanceSeen facts.seen path) hc last qWake⟩

end Kernel.Proofs.Direct.CopyGuard
