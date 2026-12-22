import Kernel.Proofs.ProcessFileRegularLiveExit
import Kernel.Proofs.ProcessFileRegularLiveIORetry
import Kernel.Proofs.ProcessFileRegularScheduler
import Kernel.Proofs.ProcessOutScheduleProof
import Kernel.Proofs.ProcessOutScheduleInstall
import Kernel.Proofs.ProcessOutScheduleFrames
import Kernel.Proofs.ProcessOutsideWait
import Kernel.Proofs.ProcessOutsidePoll
import Kernel.Proofs.ProcessOutsideRescanLaw
import Kernel.Proofs.ProcessOutsideRescan
import Kernel.Proofs.ProcessOutExecCleanupPlan
import Kernel.Proofs.ProcessOutExecReleaseAlong
import Kernel.Proofs.ProcessOutReleaseLiveFollow
import Kernel.Proofs.ProcessOutRemoveZero

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open Kernel.Spec Kernel.Spec.Platform
open ProcessOutside.ScheduleProof
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

private theorem scheduleFrom (b : PlatformState) : Continuations Parents := by
  have put : ProcessOutside.Release.Live.Put :=
    ProcessOutside.Release.Live.ofIntact ProcessOutside.inodePutIntact ⟨b.cpu.oracle,0⟩
  have releases : ProcessOutside.Exec.ReleaseAlong :=
    ProcessOutside.Exec.releaseAlong ProcessOutside.Release.Live.exitRelease put
  have reject : RejectByUser := rejectByUser releases ProcessOutside.Exec.cleanupMeta
  have rules := Regular.schedulerRules Parents.scanFrame Parents.wakeFrame
  have position : PositionLaw (Carries Parents) := by
    intro s k fr old
    exact old.read (fr.mono fun _ hp => .inl hp)
  have fixed : FrameLaw SlotModel.SysSeek.ReadByte (Carries Parents) := by
    intro s k o step old
    exact old.read step.2.1
  have release : ReleaseLaw (Carries Parents) := by
    intro w e sig b i l j _
    dsimp only
    intro _ visit _ old
    exact old.releaseVisit (a := 0x123ff00) ⟨by decide,by decide⟩ visit
  exact Regular.scheduleRows scheduleOf Parents.scanFrame Parents.wakeFrame
    retryReadParents retryWriteParents retryReadvParents retryWritevParents
    (frameRetry (T := UserTarget) rules fixed Wait.waitFrames)
    (frameRetry (T := UserTarget) rules fixed Poll.pollFrames)
    (choicePositionLaw rules position (reject.cuts rules position release))

theorem parentContinuations : Continuations Parents := by
  constructor
  · intro w e sig b j i r m x l ent ready cov next lo hi old
    exact (scheduleFrom b).answer ent ready cov next lo hi old
  · intro w e sig b j i m x l ent parked cov next lo hi old
    exact (scheduleFrom b).park ent parked cov next lo hi old
  · intro w e sig b j i m x l ent fresh cov next lo hi old
    exact (scheduleFrom b).fresh ent fresh cov next lo hi old
  · intro w e sig b j i m x l ent scan ready cov next lo hi old
    exact (scheduleFrom b).exit ent scan ready cov next lo hi old
  intro w e sig b j i n m x l ent scan decision cov next lo hi old
  exact (scheduleFrom b).fault ent scan decision cov next lo hi old

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
