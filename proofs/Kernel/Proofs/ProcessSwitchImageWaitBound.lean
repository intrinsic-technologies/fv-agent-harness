import Kernel.Proofs.BlockedOriginOther

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
set_option autoImplicit false

def WaitBound : Prop := PipeRetry.OtherCalls (fun n => n = 24 ∨ n = 30)

end Kernel.Proofs.Direct.ProcessSwitch
