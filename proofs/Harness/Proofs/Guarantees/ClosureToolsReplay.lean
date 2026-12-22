import Harness.Proofs.Guarantees.ClosurePipeHistory
import Harness.Proofs.Guarantees.ProcessWorkspaceJoin
import Harness.Proofs.Guarantees.ClosureLaunch
import Harness.Proofs.Guarantees.ClosureResultsVisits
import Harness.Proofs.ProcessWorkspaceRunProjection
import Harness.Proofs.ProcessWorkRunInherited
import Harness.Proofs.ChildCreateApply
import Kernel.Proofs.ChildCreateSchedule
import Kernel.Proofs.ChildCreateReply
import Kernel.Proofs.ProcessExecCommitRun
import Kernel.Proofs.ProcessOutExecLoad
import Kernel.Proofs.ProcessOutExecContext
import Kernel.Proofs.ProcessOutExecCleanupPlan
import Kernel.Proofs.ProcessOutExecFiles
import Harness.Proofs.Guarantees.ProcessToolsParentReplay
import Harness.Proofs.ProcessWorkRunBody
import Kernel.Proofs.ProcessSetupMkdirResult
import Harness.Proofs.ProcessResultsPrologue
import Harness.Proofs.ProcessResultsMain
import Harness.Proofs.ProcessResultsInvalid
import Harness.Proofs.ProcessResultsRunGuard
import Harness.Proofs.ProcessResultsOverflowGuard
import Harness.Proofs.ProcessResultsDecimal
import Harness.Proofs.ProcessResultsDecimalLength
import Kernel.Proofs.ChildCreateClose
import Kernel.Proofs.ChildStatusOrder
import Harness.Proofs.ChildCreatePending
import Harness.Proofs.ChildCreateRetain
import Harness.Proofs.ChildBirthOrigins
import Harness.Proofs.ProcessDisclosureCounter
import Harness.Proofs.ProcessDisclosureOrigin
import Harness.Proofs.ProcessDisclosureWorkerPump
import Harness.Proofs.ProcessResultWaitLoop
import Kernel.Proofs.ServiceNoFilePhysical
import Kernel.Proofs.ProcessSetupInitial
import Kernel.Proofs.ProcessDescriptorsCloseApplied
import Kernel.Proofs.ProcessDescriptorsResumeClosed
import Kernel.Proofs.BlockFrameCommons
import Kernel.Proofs.ProcessSwitchChoice
import Kernel.Proofs.ProcessPathSemanticsPlan
import Kernel.Proofs.ProcessFilePoolReply
import Kernel.Proofs.ProcessExecValidate

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace Harness.Proofs.Headline
open JobChannel.HTTPS.Agent
open Harness.Spec.Runtime Harness.Spec.Headline
open Kernel.Spec.Guarantees Kernel.Proofs.Direct
open Harness.Proofs.ProcessWorkspace Harness.Proofs.ProcessToolFiles
open Harness.Proofs.ProcessDisclosure

theorem closeCommandsAndWorkspaceFromReplay {forms : ProcessTools.Forms}
    (view : AfterStart ToolsView)
    (sim : ProcessSlotTransport.SlotTransportFor forms) (sites : ProcessTools.SiteForms forms)
    (file : FileEvidenceAtCuts) (kept : OpenHistoryAtCuts) (bytes : ByteHistoryAtCuts)
    (firstWorker : ChildCreate.FirstWorker) (peers : ChildCreate.PeerTables) :
    (ProcessTools.CommandCuts ∧ ProcessWorkspace.AtCuts) ∧
      (Capture.PhysicalCapture → ProcessDisclosure.Results) ∧
      Capture.AtCuts Capture.ForkParents := by
  obtain ⟨images,returns,fresh,_,launch,_⟩ := closeLaunchAtBoot
  have answer : ∀ {w e sig b}, Booted pin w e b → ProcessSwitch.AnswerReturns w e sig b := by
    intro w e sig b _
    exact @returns w e sig b
  have resumed : ChildCreate.PipeResume := ChildCreate.resume answer peers
  have failed : OpenSupport.FailedPipe := by
    intro w e sig b j l boot cov s call next number flags available neg
    exact ChildCreate.failedPipe answer peers ChildCreate.pipeOutcome
      boot cov call next number flags available neg
  have allocate : Capture.AtCuts Capture.Allocate := Capture.allocate ChildCreate.pipeReply resumed
  have commit : ProcessFiles.Exec.Commit :=
    ProcessFiles.Exec.commitStages ProcessOutside.Exec.loadBefore ProcessOutside.Exec.contextBefore
      ProcessOutside.Exec.cleanupBefore ProcessOutside.Exec.imageFiles ProcessOutside.Exec.releaseFiles
  have history : AfterStart fun r k n => ProcessView.Files.History large r.state k (k+n) :=
    fun r ed pin k n first cov => (file r ed pin _ cov).history k n first rfl
  have paths : AfterStart Paths := by
    intro r ed pin k n first cov
    exact pathsAtCalls cov first (fun m le =>
      (file r ed pin _ cov).updates k m first (Nat.add_le_add_left le k))
  have str : ProcessResults.Overflow.GuardedAppendString := ProcessResults.Overflow.guardedAppendString
  have ch : ProcessResults.Overflow.GuardedAppendChar := ProcessResults.Overflow.guardedAppendChar
  have tail : ProcessResults.Overflow.GuardedTailString := ProcessResults.Overflow.guardedTailString
  have signed : ProcessResults.Decimal.GuardedSigned := ProcessResults.Decimal.guardedSigned
  have unsigned : ProcessResults.Decimal.GuardedUnsigned := ProcessResults.Decimal.guardedUnsigned
  have inputs := commandInputs file kept paths
  have direct := guardedLeaves inputs str ch tail signed unsigned
  have tails : ProcessResults.Run.GuardedTails := ProcessResults.Run.guardedTails
    (ProcessResults.guardedErrorCall str signed ch tail) signed ProcessResults.Decimal.signedLength
  have resume : OpenSupport.DescriptorResume := ProcessDescriptors.descriptorResume
  have frame : OpenSupport.ToolsFrame := BlockFrame.toolsFrame
  have worker : ChildCreate.WorkerHistory := @frame
  have other : ChildCreate.CloseOther := ChildCreate.closeOther (ChildCreate.savedWorker firstWorker worker)
  have retained : Capture.AtCuts Capture.PendingRetention := Capture.pendingRetention worker other
  have choice : ProcessSwitch.ChoiceVisits := ProcessSwitch.ImageCuts.choice images
  have drain : Capture.AtCuts ProcessResults.Run.PartialPump := Capture.partialPumpAtCuts choice firstWorker
  have wait : Capture.AtCuts ProcessResults.Run.PartialWait := by
    intro r ed run t cov i f a live stop es j s u child out session
    exact ProcessResults.Run.partialWait (child := child) (out := out) session
  have order : ChildStatus.WaitOrder := ChildStatus.waitOrder
  have origins : Capture.AtCuts Capture.ToolOrigins := Capture.toolOriginsAtCuts Capture.forkOrderAtCuts Capture.origins
  have body : ForPrefix (ProcessTools.RunBody ProcessWorkRun.Observed) :=
    ProcessWorkRun.bodyForPrefix history allocate retained drain wait tails
  have walk : ForPrefix (ProcessTools.Main.Replay ProcessWorkRun.Observed) :=
    ProcessTools.Main.replayForPrefix Headline.pinned view sim sites launch
      ProcessSetup.readyAtFirstCall ProcessSetup.firstMkdir file kept
      ProcessResults.prologue (ProcessResults.guardedHeader ProcessResults.invalidText)
      direct body
  obtain ⟨plan,parent,closed,recorded,channels⟩ := ProcessTools.Main.parentForPrefix walk
  obtain ⟨ordinary,children,released,run⟩ :=
    runProjection ProcessPath.plan ProcessFiles.Exec.validate commit ProcessFilePool.safeReply
      choice Headline.pinned view sim sites
      history parent closed recorded allocate retained drain wait order origins
  obtain ⟨startup,rejected,entries⟩ :=
    ProcessTools.Main.workspaceForPrefix Headline.pinned view walk children
  have work := workspaceAtCuts view sim sites file kept bytes (@ServiceNoFile.atUser _) resume frame
    ProcessDescriptors.closeApplied failed parent closed ordinary entries startup rejected
    str ch tail signed unsigned children released run plan
  have commands := directLeaves inputs
    (directForPrefix Headline.pinned view sim sites children entries) startup rejected
    str ch tail signed unsigned
  refine ⟨work,?_,?_⟩
  · intro capture
    have steps : AfterStart ScratchSteps := by
      intro r ed run k n first cov
      exact scratchSteps cov first (history r ed run k n first cov)
        (descriptorResume cov resume) frame ProcessDescriptors.closeApplied failed
    have reads : Capture.AtCuts Capture.PrefixReads :=
      (Capture.retainedReads (Capture.slotsOfFirstWorker firstWorker)).2
    exact closeResultsFromVisits bootPipeHistory.1 view sim sites fresh
      ProcessSetup.readyAtFirstCall ProcessSetup.firstMkdir file kept steps capture reads
      (fun r ed run k n first cov prior two _ =>
        channels r ed run k n first cov prior two)
      ordinary commands released work.2
  have physical := physicalPrefix Headline.pinned history resume frame
    ProcessDescriptors.closeApplied failed parent closed
  have pipeRuns : ForPrefix PipeRun := by
    intro r ed run k n first cov prior two j lo hi call number
    have kind := parent r ed run k n first cov prior two j lo hi call
    exact kind.running (by rw [number]; decide)
  have vacancy := ProcessWorkspace.allocations history ordinary pipeRuns commands released physical
  exact ProcessWorkRun.forkParentsAtCuts (ProcessWorkspace.prefix_complete vacancy recorded)

end Harness.Proofs.Headline
