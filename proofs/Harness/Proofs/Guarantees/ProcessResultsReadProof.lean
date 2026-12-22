import Harness.Proofs.Guarantees.ProcessWorkspaceCommands
import Harness.Proofs.Guarantees.FileHistorySpec
import Harness.Proofs.ProcessCut
import Harness.Proofs.ProcessResultsReadError
import Harness.Proofs.ProcessResultsReadService
import Harness.Proofs.WorkRead.Service
import Harness.Proofs.WorkRead.Regular
import Harness.Proofs.WorkRead.Open
import Harness.Proofs.WorkRead.Failure

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

namespace Harness.Proofs.Headline
open JobChannel.HTTPS.Agent Harness.Spec.Headline
open Harness.Proofs.ProcessWorkspace

theorem resultsStart {r : KernelRun} {k : Nat}
    (first : Kernel.Spec.Guarantees.FirstUser r.state k) (n : Nat) : userStart r (k+n) = k := by
  obtain ⟨_,seen | ⟨_,early⟩⟩ := ProcessCut.start r (k+n)
  · exact Nat.le_antisymm (Nat.le_of_not_gt fun lt => seen.2 _ lt first.1)
      (Nat.le_of_not_gt fun lt => first.2 _ lt seen.1)
  exact (early k (Nat.le_add_right _ _) first.1).elim

theorem readResult (file : FileEvidenceAtCuts) (workspace : ProcessWorkspace.AtCuts)
    (format : ProcessResults.GuardedErrorCall) :
    AfterStart fun r k n => CommandInputs r k n → ProcessResults.Command r k n .readFile := by
  intro r ed run k n first cov inputs
  have issued := workspace r ed run (k+n) cov
  have bytes := (file r ed run (k+n) cov).isolated cov
  have eq := resultsStart first n
  rw [eq,Nat.add_sub_cancel_left] at issued bytes
  have receipts := WorkRead.service inputs.history inputs.outside inputs.kept inputs.two
    inputs.paths.first
  have service := ProcessResults.ReadFile.service pinned cov receipts (WorkRead.readsRegular cov)
  have errors := ProcessResults.ReadFile.guardedErrors WorkRead.failedOpen WorkRead.resetArgs
    WorkRead.failedRead format
  intro i f a live j s session tool start entry
  exact ProcessResults.ReadFile.command service bytes.2.2 issued.1 errors.forget
    session tool start entry

end Harness.Proofs.Headline
