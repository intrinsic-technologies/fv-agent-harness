import Harness.Proofs.WorkRead.Command
import Harness.Proofs.WorkRead.Loop
import Harness.Proofs.WorkRead.Service
import Harness.Proofs.WorkRead.Open
import Harness.Proofs.WorkRead.Body
import Harness.Proofs.ProcessResultsReadError

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.WorkRead
open Harness.Spec.Headline Harness.Spec.Runtime
open Harness.Proofs.ProcessWorkspace Harness.Proofs.ProcessToolFiles

theorem errorReplies (format : ProcessResults.GuardedErrorCall) : ErrorReplies :=
  (ProcessResults.ReadFile.guardedErrors failedOpen resetArgs failedRead format).replies

theorem readFile {r : KernelRun} {k n : Nat} (kernel : JobChannel.HTTPS.Agent.Kernel)
    (cov : r.Covered (k+n)) (paths : Paths r k n)
    (files : Kernel.Spec.Guarantees.ProcessView.Files.History large r.state k (k+n))
    (outside : ∀ m ≤ n, FilesOutsideWorkUnchanged r k m)
    (kept : OpenHistory r k (k+n)) (two : OpenTwo r k n)
    (format : ProcessResults.GuardedErrorCall) :
    ProcessTools.GuardedBody r k n .readFile ∧
    (DirectVisits r k n → Command r k n .readFile) := by
  have svc := service files outside kept two paths.first
  have errors := errorReplies format
  exact ⟨body kernel cov svc errors,fun visits => calls kernel cov visits svc openTrap errors⟩

end JobChannel.HTTPS.Agent.WorkRead
