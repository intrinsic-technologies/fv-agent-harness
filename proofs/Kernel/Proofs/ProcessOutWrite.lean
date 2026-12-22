import Kernel.Proofs.ProcessOutsideRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
set_option autoImplicit false

abbrev WriteRow : Prop := Row (fun r => r = 1)

end Kernel.Proofs.Direct.ProcessOutside
