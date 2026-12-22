import Kernel.Proofs.ProcessOutsideRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
set_option autoImplicit false

abbrev ChmodRow : Prop := Row (fun r => r = 10)

end Kernel.Proofs.Direct.ProcessOutside
