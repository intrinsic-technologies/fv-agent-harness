import Kernel.Proofs.FamilyPathsResolveCall

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {k j l : Nat} {s ret : Addr} {i : Fin 16}

def CallTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a b o => CopyTick w e sig k a b o ∨ WalkTick w e sig k a b o

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
