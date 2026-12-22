import Kernel.Proofs.HighCopyIngressCoverage
import Kernel.Proofs.FlowCertAssemblyRestCases

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

theorem PrivateSteps.ofCoverage (cov : Assembly.Slice.RestCoverage) : PrivateSteps :=
  PrivateSteps.ofRest cov

theorem laterBackingOfCoverage (cov : Assembly.Slice.RestCoverage) : LaterBacking :=
  laterBackingOfSteps (PrivateSteps.ofCoverage cov)

end Kernel.Proofs.Direct.RunIngress
