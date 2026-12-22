import Kernel.Proofs.ProcessOutsideRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
set_option autoImplicit false

abbrev RenameRow : Prop := Row (fun r => r = 15)

end Kernel.Proofs.Direct.ProcessOutside
