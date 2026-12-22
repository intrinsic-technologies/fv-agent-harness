import Kernel.Proofs.PrepQuietReadPipeRun
import Kernel.Proofs.PrepQuietReadBuffer

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
open Kernel.Spec.World
open Kernel.Proofs.Direct.UserCopy.Leaf (fault)
open Kernel.Proofs.Direct.FsRun.BadFd (ebadf)
local notation "lm" => KernelLinkMap.pinned

variable {s ret : Addr} {i : Fin 16} {w : InitialWorld} {j : Fin 128} {x y : View}

def FileCopyResult (i : Fin 16) (j : Fin 128) (s ret : Addr) (x z : View) :=
  if permitted x i (actual x j) = 0 then Advanced i j s ret (bump (actual x j)) x z
  else Stopped s ret fault x z

def FileResult (i : Fin 16) (j : Fin 128) (s ret : Addr) (x z : View) :=
  if mode x.ram j = 1 then Stopped s ret ebadf x z
  else if permitted x i (count x) = 0 then FileCopyResult i j s ret x z
  else Stopped s ret fault x z

end Kernel.Proofs.Direct.SlotModel.SysRead
