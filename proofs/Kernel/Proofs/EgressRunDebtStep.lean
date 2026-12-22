import Kernel.Proofs.EgressRunDebtService
import Kernel.Proofs.RunServiceRetire
import Kernel.Proofs.RunNmiRegistered
import Kernel.Proofs.DmaRunBoot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x d y : PlatformState} {k h : Nat} {o r : StepObs} {t : BusCpu} {i : Fin 16}

theorem UserDebt.retire
    (pre : UserDebt w (traceWith e sig b) (obsWith e sig b) k x)
    (hb : Booted pin w e b) (runtime : RunService.Runtime e sig b h k x)
    (registered : Registered x) (ret : UserRun.Retired w e sig k x i t) :
    UserDebt w (traceWith e sig b) (obsWith e sig b) (k+1)
      (complete e (raiseSignal (sig k) x) t).1 := by
  have ready := runtime.toResident.ready
  apply pre.quiet hb runtime.toScheduled runtime.history
    { ready with admin := fun _ => registered } ret.step.retire (.user ret)
  intro off
  have dma : (raiseSignal (sig k) x).nic.cfg.dma = c6iMetalLayout.nicDma := by
    rw [(raised_fields _ _).1,runtime.dma]
  exact (DmaRun.online_flag dma e t).trans ((DmaRun.user_flag hb.1 ret.writes).trans off)

theorem UserDebt.roundTrip
    (pre : UserDebt w (traceWith e sig b) (obsWith e sig b) k x)
    (hb : Booted pin w e b) (runtime : RunService.Runtime e sig b h k x)
    (registered : Registered x) (_cov : CoveredPrefix e sig b k)
    (irq : RunNmi.UserRoundTrip i w e sig k x d y o r) :
    UserDebt w (traceWith e sig b) (obsWith e sig b) (k+2) y := by
  have first := pre.retire hb runtime registered irq.retired
  have arrival := runtime.retire hb pre irq.retired
  have eq := (PlatformStepResult.next.inj (irq.retired.step.retire.symm.trans irq.trip.enter)).1
  rw [eq] at first arrival
  exact first.quiet hb arrival.toScheduled arrival.history arrival.toResident.ready
    irq.trip.leave (.empty irq.leaveReplays irq.trip.restore.stores)
    (arrival.toScheduled.driverFrame (RunService.DriverStep.nmi irq)).2

end Kernel.Proofs.Direct.EgressRun
