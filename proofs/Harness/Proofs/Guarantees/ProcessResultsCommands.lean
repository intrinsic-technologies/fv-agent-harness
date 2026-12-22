import Harness.Proofs.Guarantees.ProcessResultsReadProof
import Harness.Proofs.Guarantees.ProcessResultsListCommand
import Harness.Proofs.ProcessResultsInvoke
import Harness.Proofs.ProcessResultsEdit
import Harness.Proofs.ProcessResultsEditTail
import Harness.Proofs.ProcessResultsStatReply
import Harness.Proofs.ProcessResultsWriteFile
import Harness.Proofs.ProcessResultsRunReport
import Harness.Proofs.ProcessResultPump
import Harness.Proofs.ProcessResultWaitLoop
import Harness.Proofs.ProcessResultsOverflowGuard
import Harness.Proofs.ProcessResultsDecimal
import Harness.Proofs.ResultErrorGuard
import Harness.Proofs.WorkChmodParent
import Harness.Proofs.WorkRename.Prefix
import Harness.Proofs.WorkStat
import Harness.Proofs.ProcessWorkWrite
import Harness.Proofs.ProcessWorkRunStart
import Harness.Proofs.ProcessDisclosureInputs

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

namespace Harness.Proofs.Headline
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ProcessResults
open Harness.Proofs.ProcessWorkspace Harness.Proofs.ProcessDisclosure

private theorem checkedError : GuardedErrorCall :=
  guardedErrorCall Overflow.guardedAppendString Decimal.guardedSigned
    Overflow.guardedAppendChar Overflow.guardedTailString

private theorem ordinaryError : ErrorCall :=
  errorCall Overflow.appendString Decimal.signedDecimal Overflow.appendChar Overflow.tailString

theorem resultCommands (file : FileEvidenceAtCuts) (workspace : ProcessWorkspace.AtCuts)
    (capture : Capture.PhysicalCapture) (prefixReads : Capture.AtCuts Capture.PrefixReads) :
    AfterStart fun r k n =>
      CommandInputs r k n → AllocationVacancy r k n → ProcessResults.Commands r k n := by
  intro r ed run k n first cov data vacant
  have child := capture r ed run (k+n) cov
  have reads := prefixReads r ed run (k+n) cov
  rw [resultsStart first n,Nat.add_sub_cancel_left] at child reads
  have writing : ProcessWorkWrite.Inputs r k n :=
    ⟨Kernel.Proofs.Direct.pin_eq_pinned,pinned,cov,data.history,data.outside,data.kept,
      data.paths,data.two⟩
  have listing : WorkList.Inputs r k n :=
    ⟨pinned,cov,data.history,data.outside,data.kept,data.paths,data.two⟩
  have edits := Edit.commands (WorkChmod.chmodPrefix data.paths data.history)
    (WorkRename.renamePrefix data.history data.paths) (Stat.failureAt207a checkedError)
  exact ⟨readResult file workspace checkedError r ed run k n first cov data,
    WriteFile.result (ProcessWorkWrite.resultPath writing) Decimal.guardedSigned
      Edit.guardedTail (Stat.guardedAt207d checkedError),
    ListDir.command listing Overflow.appendString Overflow.appendChar ordinaryError,
    Stat.command (WorkStat.call data.paths data.history) checkedError Decimal.guardedUnsigned
      Edit.guardedTail,
    edits.1,edits.2,
    ProcessResults.Run.command (ProcessWorkRun.start data.history child.create vacant)
      (ProcessResults.Run.waitLoop (ProcessResults.Run.pump reads child)) child ordinaryError
      Decimal.signedDecimal Decimal.signedLength⟩

end Harness.Proofs.Headline
