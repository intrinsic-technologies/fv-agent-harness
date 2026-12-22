import Kernel.Proofs.ProcessFileBytesRescan
import Kernel.Proofs.BlockedOriginRegularUser
import Kernel.Proofs.BlockedOriginOtherProof
import Kernel.Proofs.BlockedOriginScan
import Kernel.Proofs.ProcessPipeCallSleepBound
import Kernel.Proofs.ProcessPipeCallFresh
import Kernel.Proofs.ProcessPipeUnselectedAtIssue
import Kernel.Proofs.ProcessPipeUnselectedAtFile
import Kernel.Proofs.ProcessPipeUnselectedCount
import Kernel.Proofs.ProcessPipeUnselectedFieldsProof
import Kernel.Proofs.ProcessPipeVectorFreshProof
import Kernel.Proofs.ProcessPipeVectorFreshRegularCount
import Kernel.Proofs.ProcessPipeVectorPlans
import Kernel.Proofs.ProcessOutVectorCountProof
import Kernel.Proofs.ProcessSwitchAnswerReturns
import Kernel.Proofs.RestartComplete

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open Kernel.Spec.Guarantees (Booted)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

theorem scans (cuts : ProcessSwitch.ImageCuts) : UserScans := by
  have answers : ∀ {w e sig b}, Booted pin w e b → ProcessSwitch.AnswerReturns w e sig b := by
    intro w e sig b _
    exact ProcessSwitch.ImageCuts.answerReturns cuts
  intro w e sig b d boot cov user i blocked
  exact PipeRetry.userHistoryG
    (ProcessPipeCall.scalarFreshBound ProcessPipeCall.physicalFreshScalar
      ProcessPipeCall.StrongUnselectedFresh.proved PipeRetry.peerCarries (@answers))
    (ProcessPipeVector.vectorBound ProcessPipeVector.vectorPlans PipeRetry.peerCarries)
    PipeRetry.otherBound ProcessPipeVisit.restartByUser
    ProcessPipeCall.regularFreshWriteOne
    (ProcessPipeVector.Regular.regularVector ProcessPipeVector.vectorPlans
      (ProcessOutside.vectorCountPlan ProcessPipeCall.scalarCountPlan)) boot cov user i blocked

theorem schedule : ScanBound :=
  scanOfBindings ProcessPipeCall.RetryFields.proved

end Kernel.Proofs.Direct.ProcessFileBytes
