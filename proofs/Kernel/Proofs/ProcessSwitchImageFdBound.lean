import Kernel.Proofs.ProcessSwitchImageFd
import Kernel.Proofs.BlockedOriginOther

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
set_option autoImplicit false

def FdBound : Prop := PipeRetry.OtherCalls FdCalls

end Kernel.Proofs.Direct.ProcessSwitch
