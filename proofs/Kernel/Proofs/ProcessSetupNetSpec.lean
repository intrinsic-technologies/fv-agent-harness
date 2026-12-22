import Kernel.Proofs.ProcessSetupInitialService

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
set_option autoImplicit false

def ServiceNet : Prop := ServiceCase (fun nr => nr = 34 ∨ nr = 35)

end Kernel.Proofs.Direct.ProcessSetup
