import Kernel.Proofs.ProcessSetupInitialService

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
set_option autoImplicit false

def ServiceVM : Prop := ServiceCase (fun nr => 18 ≤ nr ∧ nr ≤ 23)

end Kernel.Proofs.Direct.ProcessSetup
