import Kernel.Proofs.ProcessOutsideRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
set_option autoImplicit false

abbrev ExecRow : Prop := Row (fun r => r = 23 ∨ r = 25)

end Kernel.Proofs.Direct.ProcessOutside
