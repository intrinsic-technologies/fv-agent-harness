import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.ConfiguredImage
import Kernel.Spec.Guarantees.KernelImage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.Platform Kernel.Spec.PacketFilter
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem selectedImage : KernelImage pin Kernel.Proofs.selectedDestination :=
  Configured.kernelImage selectedDestination

end Kernel.Proofs.Direct
