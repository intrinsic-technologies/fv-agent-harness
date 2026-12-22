import Harness.Proofs.Guarantees.WorkListGuard
import Harness.Proofs.Guarantees.WorkList

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessResults.ListDir
open Harness.Proofs.ProcessWorkspace

variable {r : KernelRun} {k n : Nat}

theorem visits (d : WorkList.Inputs r k n) (append : Overflow.GuardedAppendString)
    (put : Overflow.GuardedAppendChar) (err : GuardedErrorCall) : Visits r k n :=
  guardedBody (guardedSteps WorkList.traces (guardedBatch append put)
    (guardedDenied err) (guardedFailed err) (guardedClosed append))
    (WorkList.service d) (WorkList.positive d)

end JobChannel.HTTPS.Agent.ProcessResults.ListDir
