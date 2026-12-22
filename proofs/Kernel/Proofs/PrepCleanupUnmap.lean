import Kernel.Proofs.UserFaultCleanupEvent
import Kernel.Proofs.FsRecoverySysCloseChannels
import Kernel.Proofs.RegistryPCSpan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false

def Kept (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun q x y o => CleanupStep w e sig q x y o ∧
    FsRecovery.Close.NoAllocation x.cpu.external y.cpu.external ∧ Registry.PC.skip x

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l : Nat}
  {b c : PlatformState} {o : StepObs}

theorem Kept.cleanup (h : Kept w e sig k b c o) : CleanupStep w e sig k b c o := h.1

theorem Kept.skip (h : Kept w e sig k b c o) : Registry.PC.skip b := h.2.2

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup
