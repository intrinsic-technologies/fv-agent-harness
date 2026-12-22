import Kernel.Proofs.ProcessFileBytesCallbacks
import Kernel.Proofs.ProcessFileBytesReleaseLaw
import Kernel.Proofs.ProcessOutExecCleanupPlan
import Kernel.Proofs.ProcessOutExecReleaseAlong
import Kernel.Proofs.ProcessOutReleaseLiveFollow
import Kernel.Proofs.ProcessOutReleaseLiveSweep
import Kernel.Proofs.ProcessOutRemoveZero
import Kernel.Proofs.ProcessOutScheduleInstall
import Kernel.Proofs.ProcessOutScheduleReadPlan
import Kernel.Proofs.ProcessOutScheduleReadRetry
import Kernel.Proofs.ProcessOutVectorNoFileProof
import Kernel.Proofs.ProcessOutWriteNoFilePhysical
import Kernel.Proofs.ProcessOutsidePoll
import Kernel.Proofs.ProcessOutsideRescan
import Kernel.Proofs.ProcessOutsideWait
import Kernel.Proofs.RestartFileChoice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open ProcessOutside ProcessOutside.ScheduleProof
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

theorem byteRelease : Exec.ReleaseAlong := by
  intro w e sig k b s i ad ret env sel pc sp arg stack fetch res cur
  exact @Exec.releaseAlong _ Release.Live.exitRelease
    (Release.Live.ofIntact inodePutIntact ⟨b.cpu.oracle,0⟩)
    w e sig k b s i ad ret env sel pc sp arg stack fetch res cur

theorem scanOfBindings (bindings : RetryBindings) : ScanBound :=
  scanBound
    (callbackG bindings (Read.scalarFrames Read.scalarPlan) noFilePlan
      (Read.vectorFrames Read.vectorPlan) (vectorNoFilePlan noFilePlan)
      Wait.waitFrames Poll.pollFrames)
    (ProcessPipeVisit.restartPreservesFilesOf preservesRows positionLaw
      (installWithFrames preservesRows positionLaw)
      (rejectByUser byteRelease Exec.cleanupMeta) releaseLaw)

end Kernel.Proofs.Direct.ProcessFileBytes
