import Kernel.Proofs.FsSyscallSysCloseBody

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {i : Fin 16} {s dest : Addr} {words : Nat} {x : View} {U : Fin 4 → Prop}

end Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
