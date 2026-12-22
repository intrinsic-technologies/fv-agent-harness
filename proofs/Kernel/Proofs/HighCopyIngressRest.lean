import Kernel.Proofs.NicAdminMacRestStep
import Kernel.Proofs.HighCopyDeviceTick
import Kernel.Proofs.HighCopyIngressSteps

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState}
  {k l : Nat} {i : Fin 16} {o : StepObs} {model : PlatformState}

theorem PrivateStep.restTick (h : NicAdmin.Mac.RestTick w e sig model k x y o) :
    PrivateStep w e sig b k x y o := Or.inr h.replays

end Kernel.Proofs.Direct.RunIngress
