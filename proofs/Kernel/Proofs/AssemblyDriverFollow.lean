import Kernel.Proofs.AssemblyDriverAvoid
import Kernel.Proofs.SlotModelHistoryPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Driver
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a c : PlatformState} {i : Fin 16} {x : View} {Q : View → Prop} {o : StepObs}

def Step (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => History.Step w e sig k a c o ∧ StoresAvoid Miss e sig k a

end Kernel.Proofs.Direct.SlotModel.SysTransition.Driver
