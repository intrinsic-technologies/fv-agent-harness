import Kernel.Proofs.RunServiceCleanup
import Kernel.Proofs.ScheduleRunTrapSwitch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {x y : PlatformState} {k : Nat} {o : StepObs} {i : Option (Fin 16)}

theorem FlagSkip.interruption (h : SlotModel.Trap.Interruption w e sig k x y o) :
    FlagSkip e sig k x y o :=
  .ofBefore h.beforeStore

end Kernel.Proofs.Direct.RunService
