import Kernel.Proofs.ProcessFilesDomainVisit
import Kernel.Proofs.ProcessFilesMkdirEffect
import Kernel.Proofs.ProcessFilesChmodSource
import Kernel.Proofs.ProcessPathSemanticsPlan
import Kernel.Proofs.ProcessFilePoolReply
import Kernel.Proofs.ProcessOutScheduleProof
import Kernel.Proofs.ProcessOutsideWait
import Kernel.Proofs.ProcessOutsidePoll
import Kernel.Proofs.ProcessOutsideRescan
import Kernel.Proofs.ProcessOutExecLoad
import Kernel.Proofs.ProcessOutExecContext
import Kernel.Proofs.ProcessOutExecCleanupPlan
import Kernel.Proofs.ProcessOutExecReleaseAlong
import Kernel.Proofs.ProcessOutReleaseLiveFollow
import Kernel.Proofs.ProcessOutReleaseLiveSweep
import Kernel.Proofs.ProcessOutRemoveZero

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Statement
open ProcessOutside.ScheduleProof
open SlotModel.FsRun.SysOpen.Effect (copySemantics)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}

theorem domainAtCall : DomainAtCall w e sig b := by
  have put : ProcessOutside.Release.Live.Put :=
    ProcessOutside.Release.Live.ofIntact ProcessOutside.inodePutIntact ⟨b.cpu.oracle,0⟩
  have releases : ProcessOutside.Exec.ReleaseAlong :=
    ProcessOutside.Exec.releaseAlong ProcessOutside.Release.Live.exitRelease put
  intro i j hb cov call
  exact domainFromPlans ProcessPath.domainPlan ProcessFilePool.safeReply
    ProcessOutside.Exec.loadMeta ProcessOutside.Exec.contextMeta ProcessOutside.Exec.cleanupMeta
    scheduleOf Wait.waitFrames Poll.pollFrames
    (rejectByUser releases ProcessOutside.Exec.cleanupMeta) hb cov call

theorem mkdirEffectFor : EffectFor w e sig b 12 :=
  mkdirEffect ProcessPath.plan arrivedSource copySemantics domainAtCall

end Kernel.Proofs.Direct.ProcessFiles
