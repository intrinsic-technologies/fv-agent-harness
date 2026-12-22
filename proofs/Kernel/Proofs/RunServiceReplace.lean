import Kernel.Proofs.NicBarSlotKernel
import Kernel.Proofs.RunServiceStores

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k j h n : Nat} {v : View} {Q : View → Prop}
  {c : RxCompletion} {live : List RxCompletion}

def ReplaceStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x y o => SlotModel.HighCert.KernelSecure NicBar.RxRing SqWrite w e sig k x y o ∨
    NicBar.KernelChecked w e sig k x y o

end Kernel.Proofs.Direct.RunService
