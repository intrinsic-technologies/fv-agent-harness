import Harness.Proofs.Guarantees.WorkListCommand
import Harness.Proofs.Guarantees.WorkListNext
import Harness.Proofs.Guarantees.WorkListTrace
import Harness.Proofs.ProcessResultsListObserved
import Harness.Proofs.ProcessResultsListBatch
import Harness.Proofs.ProcessResultsListClose
import Harness.Proofs.ProcessResultsListErrors

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

namespace Harness.Proofs.ProcessWorkspace.WorkList
open JobChannel.HTTPS.Agent
open JobChannel.HTTPS.Agent.ProcessResults (ErrorCall)
open JobChannel.HTTPS.Agent.ProcessResults.Overflow (AppendString AppendChar)

variable {r : KernelRun} {k n : Nat}

theorem positive (d : Inputs r k n) : Positive r k n := by
  intro e s t res file pos ptr
  obtain ⟨raw,names,_,records,count,small,data⟩ :=
    ProcessResults.ListDir.observed d.history res file pos ptr
  exact ⟨raw,names,records,count,small,data⟩

theorem routes (append : AppendString) (put : AppendChar) (err : ErrorCall) :
    ProcessResults.ListDir.Steps :=
  ProcessResults.ListDir.steps traces (ProcessResults.ListDir.batch append put)
    (ProcessResults.ListDir.denied err) (ProcessResults.ListDir.failed err)
    (ProcessResults.ListDir.closed append)

theorem command (d : Inputs r k n) (visits : DirectVisits r k n)
    (append : AppendString) (put : AppendChar) (err : ErrorCall) :
    Command r k n .listDir :=
  listings d visits (routes append put err) (positive d)

end Harness.Proofs.ProcessWorkspace.WorkList
