import Kernel.Proofs.ProcessSetupInitialService

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
set_option autoImplicit false

def ServiceScalar : Prop :=
  ServiceCase (fun nr => nr ≤ 1 ∨ (5 ≤ nr ∧ nr ≤ 7) ∨ (27 ≤ nr ∧ nr ≤ 29))

end Kernel.Proofs.Direct.ProcessSetup
