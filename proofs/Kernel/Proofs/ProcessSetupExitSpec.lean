import Kernel.Proofs.ProcessSetupInitialService

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
set_option autoImplicit false

def ServiceExit : Prop :=
  ServiceCase (fun nr => nr = 25 ∨ nr = 26 ∨ 31 ≤ nr)

end Kernel.Proofs.Direct.ProcessSetup
