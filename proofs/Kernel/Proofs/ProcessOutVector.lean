import Kernel.Proofs.ProcessOutsideRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside

abbrev VectorRow : Prop := Row (fun r => r = 3)

end Kernel.Proofs.Direct.ProcessOutside
