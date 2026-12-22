import Kernel.Proofs.ProcessFileBlocksHandlers
import Kernel.Proofs.ProcessFileRegularScheduler
import Kernel.Proofs.ProcessFileSparseBoot
import Kernel.Proofs.ProcessFileSparseHandlers
import Kernel.Proofs.ProcessOutScheduleProof
import Kernel.Proofs.ProcessOutScheduleInstall
import Kernel.Proofs.ProcessOutsideWait
import Kernel.Proofs.ProcessOutsidePoll
import Kernel.Proofs.ProcessOutsideRescanLaw
import Kernel.Proofs.ProcessOutsideRescan
import Kernel.Proofs.ProcessOutRemoveZero
import Kernel.Proofs.ProcessOutReleaseLiveFollow
import Kernel.Proofs.ProcessOutReleaseLiveSweep
import Kernel.Proofs.ProcessOutExecReleaseAlong
import Kernel.Proofs.ProcessOutExecCleanupPlan
import Kernel.Proofs.ProcessOutExecLoad
import Kernel.Proofs.ProcessOutExecContext
import Kernel.Proofs.ProcessPathSemanticsPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open ProcessOutside.ScheduleProof
open Regular (Carries UserTarget)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

private theorem blockContinuations (b : PlatformState) : Regular.Continuations CheckedBlocks := by
  have rules := Regular.schedulerRules CheckedBlocks.scanFrame CheckedBlocks.wakeFrame
  have position : PositionLaw (Carries CheckedBlocks) := by
    intro s k fr old
    exact old.read (fr.mono fun _ hp => .inl hp)
  have tick : FrameLaw SlotModel.SysSeek.ReadByte (Carries CheckedBlocks) := by
    intro s k o hit old
    exact old.read hit.2.1
  have release : ReleaseLaw (Carries CheckedBlocks) := by
    intro w e sig boot i l j _
    dsimp only
    intro _ visit _ old
    exact old.releaseVisit (a := 0x123ff00) ⟨by decide,by decide⟩ visit
  have put : ProcessOutside.Release.Live.Put :=
    ProcessOutside.Release.Live.ofIntact ProcessOutside.inodePutIntact ⟨b.cpu.oracle,0⟩
  have along : ProcessOutside.Exec.ReleaseAlong :=
    ProcessOutside.Exec.releaseAlong ProcessOutside.Release.Live.exitRelease put
  have reject := rejectByUser along ProcessOutside.Exec.cleanupMeta
  exact Regular.scheduleRows scheduleOf CheckedBlocks.scanFrame CheckedBlocks.wakeFrame
    CheckedBlocks.retryRead CheckedBlocks.retryWrite CheckedBlocks.retryReadv CheckedBlocks.retryWritev
    (frameRetry (T := UserTarget) rules tick Wait.waitFrames)
    (frameRetry (T := UserTarget) rules tick Poll.pollFrames)
    (choicePositionLaw rules position (reject.cuts rules position release))

theorem blocksAtCalls {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} : BlockAtCall w e sig b := by
  intro i j boot cov call
  have routes := blockContinuations b
  exact blockAtCallOfHandlers initialBlocks (CheckedBlocks.writes routes.answer routes.park)
    ProcessPath.plan ProcessOutside.Exec.loadMeta ProcessOutside.Exec.contextMeta
    ProcessOutside.Exec.cleanupMeta routes.answer routes.park routes.fresh routes.exit routes.fault
    boot cov call

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
