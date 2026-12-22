import Kernel.Proofs.HighCopyIngressRestCoverage
import Kernel.Proofs.FlowCertAssemblyRestCoverage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

theorem laterBackingOfCases {poll : Invariant} (h : Assembly.Slice.RestCostedCases poll) :
    LaterBacking :=
  laterBackingOfCoverage h.coverage

end Kernel.Proofs.Direct.RunIngress
