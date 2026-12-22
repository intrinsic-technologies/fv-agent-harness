import Kernel.Proofs.NicAdminMacRestCoverage
import Kernel.Proofs.FlowCertAssemblyRestCoverage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (RestCostedCases)

set_option autoImplicit false

variable {poll : Invariant}

theorem RestCostedCases.macAdoption (h : RestCostedCases poll) : Kernel.Proofs.Checked.selectedMacAdoption :=
  RestCoverage.macAdoption h.coverage

end Kernel.Proofs.Direct.NicAdmin.Mac
