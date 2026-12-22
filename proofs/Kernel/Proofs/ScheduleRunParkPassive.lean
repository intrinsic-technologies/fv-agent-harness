import Kernel.Proofs.ProcessRingsStep
import Kernel.Proofs.ScheduleRunParkWakeTrace
import Kernel.Proofs.ScheduleRunParkPhysical
import Kernel.Proofs.RunGuardPhysicalScan
import Kernel.Proofs.AssemblyPhysicalPassive
import Kernel.Proofs.ScheduleRunParkSwitchGuard

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (StrongTick)
open NetRun.DenialVisit (PassiveSite)
open SlotModel.FaultDispatch.PrepCleanup (RootRich)
open SlotModel.NanoTime.Sys (clockBytes)
open SlotModel.SysTransition (rax_nat NoRowChange)
open ProcessRun (field_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i : Option (Fin 16)} {v : Fin 16} {k : Nat} {o : StepObs}

theorem ScanLog.row {q : Addr} (hp : BootRows q) : ScanLog.kept q := by
  have := hp.bounds
  exact .inr ⟨by omega,by omega⟩

variable [Kernel.Proofs.NetworkConfig]

theorem parkPassiveSite (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (step : Schedule.TrapSwitchCheck w e sig i k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k))
    (rows : NoRowChange (traceWith e sig b k) (traceWith e sig b (k+1)))
    (rx : (traceWith e sig b k).cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (fr : Frame (fun p => NetRun.BudgetBytes p ∨ Window 0x62a9e0 2 p)
      (traceWith e sig b k).cpu.external (traceWith e sig b (k+1)).cpu.external) :
    PassiveSite e sig b k := by
  obtain ⟨access,stores⟩ := parkSwitchGuard hb rfl edge step
  exact ⟨fun _ pc => (rx pc).elim,.inr (.inr ⟨NetRun.kernel_gap step.priv.1,fun _ => access⟩),
    stores,fr,rows.actual⟩

theorem parkScanSite (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (step : RootRich w e sig i k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (rows : NoRowChange (traceWith e sig b k) (traceWith e sig b (k+1)))
    (rx : (traceWith e sig b k).cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
    (fr : Frame ScanLog.kept (traceWith e sig b k).cpu.external (traceWith e sig b (k+1)).cpu.external) :
    PassiveSite e sig b k :=
  parkPassiveSite hb edge step.1.1.1 rows rx (fr.mono fun _ hp => hp.elim ScanLog.budget ScanLog.admin)

theorem parkScanChecks (hw : valid w) (step : RootRich w e sig i k a c o) :
    StrongTick w e sig b k a c o ∧ RunService.GuardedCpu w e sig k a c o :=
  ⟨⟨parkRootRest step,parkRootPaired step⟩,parkRootDevice hw step.1.1.1 step.1.2.2⟩

theorem ParkSwitchTick.frame (s : ParkSwitchTick w e sig i k a c o) (hw : valid w) :
    Frame ScanLog.kept a.cpu.external c.cpu.external :=
  s.stable.mono fun _ hp => Inputs.stable hw (ScanLog.input hp)

theorem ParkWakeTick.checks (s : ParkWakeTick v w e sig k a c o) (hw : valid w) :
    StrongTick w e sig b k a c o ∧ RunService.GuardedCpu w e sig k a c o :=
  ⟨⟨ParkWake.rest s.step,ParkWake.paired s.step⟩,
    parkRootDevice (dest := none) hw (.inl s.step.1) s.step.2.2.1⟩

theorem ParkWakeTick.clock (s : ParkWakeTick v w e sig k a c o) :
    Frame clockBytes a.cpu.external c.cpu.external := by
  apply s.outside.mono
  intro p hp
  have ra := rax_nat v
  have st := field_nat v (off := 688) (by decide)
  refine ⟨ScanLog.input (ScanLog.clock hp),?_⟩
  unfold clockBytes Window at hp
  unfold Window
  omega

theorem ParkWakeTick.site
    (s : ParkWakeTick v w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    PassiveSite e sig b k := by
  have rows : NoRowChange (traceWith e sig b k) (traceWith e sig b (k+1)) := by
    refine ⟨s.outside.mono ?_,?_⟩
    · intro p hp
      have ra := rax_nat v
      have st := field_nat v (off := 688) (by decide)
      have := hp.bounds
      refine ⟨ScanLog.input (ScanLog.row hp),?_⟩
      unfold Window
      omega
    intro _ pc _ next
    rcases s.source with irq | ⟨_,_,(⟨loc,_⟩ | ⟨loc,_⟩),_⟩
    · exact ProcessPipeCall.pauseNotStore irq (.inl ⟨pc,next⟩)
    all_goals rw [loc] at pc; exact absurd pc (by decide)
  refine parkPassiveSite (i := none) hb edge (.inl s.step.1) rows s.rx (s.outside.mono ?_)
  intro p hp
  have ra := rax_nat v
  have st := field_nat v (off := 688) (by decide)
  refine ⟨ScanLog.input (hp.elim ScanLog.budget ScanLog.admin),?_⟩
  unfold NetRun.BudgetBytes Window at hp
  unfold Window
  omega

end Kernel.Proofs.Direct.RunGuardCold
