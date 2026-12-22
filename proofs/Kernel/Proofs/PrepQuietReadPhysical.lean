import Kernel.Proofs.PrepQuietReadPlan
import Kernel.Proofs.PrepQuietReadTables

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Layout
open Kernel.Proofs.Direct.PrepCopy.Pipe (headAddr head_inside count_inside)
local notation "lm" => KernelLinkMap.pinned

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState}
  {i : Fin 16} {s ret : Addr} {m r t : Ram}

end Kernel.Proofs.Direct.SlotModel.SysRead
