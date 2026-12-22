import Kernel.Proofs.PrepQuietReadSecureCopy
import Kernel.Proofs.FsRunReadPublicCopy

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

open Kernel.Spec.World Kernel.Spec.Layout Kernel.Spec.Statement Kernel.Spec.Execution
namespace Secure

local notation "lm" => KernelLinkMap.pinned

variable {s ret : Addr} {w : InitialWorld} {x y z : View} {i : Fin 16} {j : Fin 128}

end Secure
end Kernel.Proofs.Direct.SlotModel.SysRead
