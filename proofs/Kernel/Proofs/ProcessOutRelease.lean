import Kernel.Proofs.ProcessOutsideRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
set_option autoImplicit false

abbrev ReleaseRow : Prop := Row (fun r => r = 5 ∨ r = 28)

end Kernel.Proofs.Direct.ProcessOutside
