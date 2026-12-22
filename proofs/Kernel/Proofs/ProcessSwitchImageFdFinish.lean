import Kernel.Proofs.ProcessSwitchImageFdTransfer
import Kernel.Proofs.BlockedOriginOrdinary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
set_option autoImplicit false

theorem fdBound : FdBound :=
  fdBoundOf PipeRetry.beforeBound PipeRetry.ordinaryKeeps

end Kernel.Proofs.Direct.ProcessSwitch
