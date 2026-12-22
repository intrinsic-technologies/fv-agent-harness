import Kernel.Proofs.MacLogJournal
import Kernel.Proofs.SlotModelPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def Replayed (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x y o => SlotModel.Interruption w e sig k x y o ∧
    MacLog.Replays e (raiseSignal (sig k) x)

end Kernel.Proofs.Direct.RunService
