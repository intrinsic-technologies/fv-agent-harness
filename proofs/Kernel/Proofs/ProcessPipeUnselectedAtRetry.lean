import Kernel.Proofs.ProcessPipeUnselectedPlan
import Kernel.Proofs.ProcessPipeUnselectedRetry
import Kernel.Proofs.PipeRetryRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
set_option autoImplicit false
set_option maxRecDepth 8192

theorem StrongUnselectedRetry.proved : StrongUnselectedRetry :=
  strongUnselectedRetry scalarPlan PipeRetry.liftScalar

end Kernel.Proofs.Direct.ProcessPipeCall
