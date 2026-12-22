import Kernel.Proofs.PipeRetryVisits
import Kernel.Proofs.ProcessSwitchRetryReads
import Kernel.Proofs.ProcessSwitchPeerReads
import Kernel.Proofs.ProcessSwitchPeerCut

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open ProcessSwitch ProcessPipeCall
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 480000

theorem waitingScans (cuts : ImageCuts) : WaitingScans where
  retry entry le user := retryPeerByUser entry le user
  step old stop le ne facts pick run := waitingPeerStep old stop le ne facts pick run
  visit boot cov next jt tl ne site held :=
    cuts.waitingVisit boot cov next (.inr rfl) jt tl ne site held

theorem retryFromImages (cuts : ImageCuts) (endpoint : BlockedEndpoint)
    (lift : LiftPlan) (receipts : Receipts) : ScalarRetry :=
  forwardScalarRetry (waitingScans cuts) endpoint lift receipts

end Kernel.Proofs.Direct.PipeRetry
