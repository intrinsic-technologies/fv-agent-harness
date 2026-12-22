import Kernel.Proofs.BlockedOriginOther

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
set_option autoImplicit false

def PathBound : Prop := OtherCalls (fun n => n = 4 ∨ 8 ≤ n ∧ n ≤ 17)

end Kernel.Proofs.Direct.PipeRetry
