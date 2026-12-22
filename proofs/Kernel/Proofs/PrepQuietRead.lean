import Kernel.Proofs.PrepQuietReadResult

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
open Kernel.Spec.World
open Kernel.Proofs.Direct.FsRun.BadFd (ebadf)
local notation "lm" => KernelLinkMap.pinned

variable {w : InitialWorld} {i : Fin 16} {d : Fin 32} {s ret v : Addr}
  {x y : View} {j : Fin 128} {n : Nat}

end Kernel.Proofs.Direct.SlotModel.SysRead
