import Kernel.Proofs.RamfsAssembleRun
import Kernel.Proofs.NicExecPrologue
import Kernel.Proofs.RegistryPCPrepare

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.PC
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Direct
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

registry_mixed Ramfs.run
registry_mixed NicExec.prologue

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {i len : Nat} {b a : PlatformState} {x : View}

end Kernel.Proofs.Registry.PC
