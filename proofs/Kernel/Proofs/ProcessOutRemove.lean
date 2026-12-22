import Kernel.Proofs.ProcessOutsideRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
set_option autoImplicit false

abbrev RemoveRow : Prop := Row (fun r => r = 13 ∨ r = 14)

end Kernel.Proofs.Direct.ProcessOutside
