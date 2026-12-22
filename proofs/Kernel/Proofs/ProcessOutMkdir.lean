import Kernel.Proofs.ProcessOutsideRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
set_option autoImplicit false

abbrev MkdirRow : Prop := Row (fun r => r = 12)

end Kernel.Proofs.Direct.ProcessOutside
