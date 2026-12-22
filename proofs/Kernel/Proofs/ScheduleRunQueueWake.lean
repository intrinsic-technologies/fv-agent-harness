import Kernel.Proofs.ScheduleRunParkLocalAdvance
import Kernel.Proofs.ScheduleRunQueueReloadFrame

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (VisitInvariant AtCut PhysicalTick PhysicalPlan QueueCut)
open SlotModel.Schedule (roundSlot retryWrite wakeRam retryCheckCost)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 490000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a : PlatformState} {u : Option (Fin 16)} {ret r : Addr}
  {start k j l m first n : Nat} {idle flag : Bool} {v : Fin 16}

theorem queueWakeFrame
    (fr : Frame Inputs (if retryWrite x.cpu.external v r then
      wakeRam x.cpu.external v r else x.cpu.external) y.cpu.external) : ReloadFrame x y := by
  by_cases write : retryWrite x.cpu.external v r
  · rw [ite_eq_left write] at fr
    apply (SlotModel.Schedule.wake_outside fr).mono
    intro p hp
    have := reloadRange hp
    have ra := SlotModel.SysTransition.rax_nat v
    have st := Direct.ProcessRun.field_nat v (off := 688) (by decide)
    refine ⟨ScanLog.input (reloadScan hp),?_,?_⟩
    · unfold Window
      omega
    · unfold Window
      omega
  rw [ite_eq_right write] at fr
  exact fr.mono fun _ hp => ScanLog.input (reloadScan hp)

variable [Kernel.Proofs.NetworkConfig]

theorem ParkHandler.advanceQueueCut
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
  have firstPlan := prior.scanQueuePlan cut out.facts (p.restoreTrace prev out) queue
  refine parkContinue cut out.facts.seen ⟨if flag then 15 else 2,by split <;> decide,firstPlan⟩ ?_
  rintro t c now _ ⟨⟨⟨_,_,done,facts,bound,before,wait⟩,atRestore⟩,qRestore⟩
  have check := facts.checkWakeTrace done.cursor done.pc done.sp
  have plan := parkVisitCarry.advancePlan now facts.seen facts.common.device facts.registered
    check.history
  suffices ∃ d, Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b)
      ((retryCheckCost c.cpu.external (roundSlot first n) +
        if retryWrite c.cpu.external (roundSlot first n) c.cpu.GPR[0] then 2 else 0) + d)
      t c (fun s z => (WaitingCut w e sig b x n s z ∧ ParkLocal (traceWith e sig b) s z) ∧
        QueueCut e sig b s z) by
    obtain ⟨_,tail⟩ := this
    exact ⟨_,tail⟩
  apply Cost.bindVariable plan.history
  rintro q d ⟨path,_,log,_,hc,fr,hit⟩
  have atWake := atRestore.checkedWake now path hc.ready.core.priv log fr
  have wakeFr := queueWakeFrame fr
  have qWake := qRestore.quiet cut.boot log
    (fun s => (ParkAdvanceTick.checks (b := b) s cut.boot.1).2.toQuietCpu)
    (Frame.mono wakeFr fun _ hp => .inl hp) (Frame.mono wakeFr fun _ hp => .inr hp)
  obtain ⟨_,_,last⟩ := hc.afterCheckScan (p.keepsWaiting out done fr) bound p.entry.lt before wait fr hit
  exact ⟨_,atWake.scanQueuePlan (now.advanceSeen facts.seen path) hc last qWake⟩

end Kernel.Proofs.Direct.RunGuardCold
