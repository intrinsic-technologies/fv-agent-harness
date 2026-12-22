import Kernel.Proofs.ProcessSwitchImage
import Kernel.Proofs.BlockedOriginOther

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
set_option autoImplicit false

def NetCalls : Prop := ImageCalls (fun n => 32 ≤ n ∧ n ≤ 36)

def NetOther : Prop := PipeRetry.OtherCalls (fun n => 32 ≤ n ∧ n ≤ 36)

end Kernel.Proofs.Direct.ProcessSwitch
