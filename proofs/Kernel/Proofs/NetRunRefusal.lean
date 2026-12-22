import Kernel.Proofs.NetRunSaved
import Kernel.Proofs.SysTransitionQueued

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.World
open Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k j l n : Nat} {o : StepObs} {s : Fin 16}
  {ip r ret f p : Addr} {slot : Option (Fin 16)} {x : View}

theorem saved_refusal {states : TraceStates} (q : Queued w e states j s denied c) :
    SlotModel.NetRun.Denial.Saved s c.cpu.external :=
  Eq.mp (congrArg (SlotModel.NetRun.Denial.Saved s)
    (show (view c).ram = c.cpu.external from rfl))
    (SlotModel.NetRun.Denial.Saved.atSchedule (ScheduledAnswer.saved q.toScheduledAnswer))

end Kernel.Proofs.Direct.NetRun
