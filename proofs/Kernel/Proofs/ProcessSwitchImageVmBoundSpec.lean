import Kernel.Proofs.BlockedOriginOther

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
set_option autoImplicit false

def VmOther : Prop := OtherCalls (fun n => (18 ≤ n ∧ n ≤ 21) ∨ n = 23)

end Kernel.Proofs.Direct.PipeRetry
