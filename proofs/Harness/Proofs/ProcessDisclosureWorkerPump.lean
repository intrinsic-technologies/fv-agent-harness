import Harness.Proofs.ChildCreatePending
import Harness.Proofs.ChildCreateRetain
import Harness.Proofs.ProcessDisclosurePaired
import Harness.Proofs.ProcessResultPump
import Kernel.Proofs.BlockFrameCommons
import Kernel.Proofs.ChildCreateClose
import Kernel.Proofs.ChildRowReply
import Kernel.Proofs.ProcessPipeVectorRowsPieces
import Kernel.Proofs.ProcessSwitchAnswerReturns

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
namespace Harness.Proofs.ProcessDisclosure.Capture
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct
open JobChannel.HTTPS.Agent

theorem readVisitsOfChoice (choose : ProcessSwitch.ChoiceVisits) : AtCuts ReadVisits :=
  readVisitsAtCuts (ChildRow.workerPlan ProcessPipeVector.Rows.Pieces.pieces)
    BlockFrame.atRetry (fun _ => ProcessSwitch.ChoiceVisits.answerReturns choose)

theorem slotsOfFirstWorker (first : ChildCreate.FirstWorker) : AtCuts SlotRetention :=
  slotRetention BlockFrame.toolsFrame
    (ChildCreate.closeOther (ChildCreate.savedWorker first BlockFrame.toolsFrame))

theorem partialPumpAtCuts (choose : ProcessSwitch.ChoiceVisits)
    (first : ChildCreate.FirstWorker) : AtCuts ProcessResults.Run.PartialPump := by
  intro r ed run t cov
  have reads := readVisitsOfChoice choose r ed run t cov
  have prefixReads := (retainedReads (slotsOfFirstWorker first)).2 r ed run t cov
  intro i f a live j s u row pipe fork shut stop session
  exact ProcessResults.Run.partialPump prefixReads reads.landings.positive session

end Harness.Proofs.ProcessDisclosure.Capture
