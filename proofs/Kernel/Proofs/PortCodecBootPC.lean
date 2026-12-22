import Kernel.Proofs.PortCodecResponse
import Kernel.Proofs.RegistryPCStrings

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PortCodec
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {model : PlatformState}

theorem bootResponsePC (hb : Booted pin w e model) (sig : SignalSchedule) :
    Resume.PlanCost e sig (KernelEarly w e sig) (Ramfs.total w + 15) 0 model
      (ResponseHistory w e sig model) := by
  have first := (Registry.PC.scheduledRamfs hb sig).map (Q := KernelEarly w e sig)
    (fun _ _ _ _ _ h => coldEarly h)
  apply first.bind (m := 15)
  rintro _ _ ⟨⟨_,ret⟩,prior,strings⟩
  exact responseTail hb ret prior strings

end Kernel.Proofs.Direct.PortCodec
