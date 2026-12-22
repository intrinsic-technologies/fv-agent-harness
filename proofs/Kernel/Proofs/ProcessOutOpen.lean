import Kernel.Proofs.ProcessOutsideRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
set_option autoImplicit false

abbrev OpenRow : Prop := Row (fun r => r = 4)

end Kernel.Proofs.Direct.ProcessOutside
