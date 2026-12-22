import Kernel.Proofs.ProcessFileRegularScheduler
import Kernel.Proofs.ProcessFileRegularLiveExec
import Kernel.Proofs.ProcessFileRegularReadRetry
import Kernel.Proofs.ProcessFileRegularReadvRow
import Kernel.Proofs.ProcessFileRegularReadvTop
import Kernel.Proofs.ProcessFileSparseRetry
import Kernel.Proofs.ProcessFilesWriteLeafLiveProof
import Kernel.Proofs.ProcessOutVectorRecords
import Kernel.Proofs.ProcessOutsideRescanLaw
import Kernel.Proofs.ProcessOutsideWaitSpec
import Kernel.Proofs.ProcessOutScheduleInstall

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open ProcessOutside.ScheduleProof
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem LiveTables.positionLaw : PositionLaw (Carries LiveTables) := by
  intro s k fr old
  exact old.frame (fr.mono fun _ hp => .inl hp)

theorem liveContinuations [Kernel.Proofs.NetworkConfig] (law : ScheduleLaw (Carries LiveTables) UserTarget)
    (lift : ProcessOutside.LiftRecords LiveTables) (wait : WaitFrames) (poll : PollFrames)
    (reject : RejectByUser) : Continuations LiveTables := by
  have rules := schedulerRules LiveTables.scanFrame LiveTables.wakeFrame
  have tick : FrameLaw SlotModel.SysSeek.ReadByte (Carries LiveTables) := by
    intro s k o hit old
    exact old.frame hit.2.1
  have release : ReleaseLaw (Carries LiveTables) := by
    intro w e sig b i l j _
    dsimp only
    intro _ visit _ old
    exact old.releaseVisit (a := 0x123ff00) ⟨by decide,by decide⟩ visit
  have write : WriteLeaf.LivePlan := WriteLeaf.livePlan LiveTables.framed
  have frame : ∀ {m n}, Frame SlotModel.SysSeek.ReadByte m n → LiveTables m → LiveTables n :=
    fun fr old => old.frame fr
  exact Regular.scheduleRows law LiveTables.scanFrame LiveTables.wakeFrame
    (Regular.readRetry LiveTables.read frame) (WriteLeaf.scalarRetryOf (P := LiveTables) write)
    (readvRetry readvMotion LiveTables.read) (WriteLeaf.vectorRetry (lift write LiveTables.framed))
    (frameRetry (T := UserTarget) rules tick wait) (frameRetry (T := UserTarget) rules tick poll)
    (choicePositionLaw (T := UserTarget) rules LiveTables.positionLaw (reject.cuts rules LiveTables.positionLaw release))

end Kernel.Proofs.Direct.ProcessFiles.Regular
