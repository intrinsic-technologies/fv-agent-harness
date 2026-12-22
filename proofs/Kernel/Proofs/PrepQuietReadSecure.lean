import Kernel.Proofs.PrepQuietReadSecureFile
import Kernel.Proofs.PrepQuietReadSecureStart
import Kernel.Proofs.PrepQuietReadRetry

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

open Kernel.Spec.World Kernel.Spec.Layout Kernel.Spec.Statement Kernel.Spec.Execution
namespace Secure

open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
local notation "lm" => KernelLinkMap.pinned
variable {w : InitialWorld} {i : Fin 16} {d : Fin 32} {s ret : Addr}
  {x : View} {j : Fin 128} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat} {b : PlatformState}

end Secure
end Kernel.Proofs.Direct.SlotModel.SysRead
