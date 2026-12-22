import Harness.Proofs.Guarantees.ProcessResultsList
import Harness.Proofs.Guarantees.WorkList

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessResults.ListDir
open Harness.Proofs.ProcessWorkspace

theorem command {r : KernelRun} {k n : Nat} (files : WorkList.Inputs r k n)
    (append : Overflow.AppendString) (put : Overflow.AppendChar) (err : ErrorCall) :
    ProcessResults.Command r k n .listDir :=
  result (WorkList.routes append put err) (WorkList.service files) files.history

end JobChannel.HTTPS.Agent.ProcessResults.ListDir
