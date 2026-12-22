import Kernel.Proofs.ProcessPipeCallPipes
import Kernel.Proofs.ProcessPipeCallCompletion
import Kernel.Proofs.ProcessPipeCallReturn
import Kernel.Proofs.ProcessPipeVisitHistory
import Kernel.Proofs.ProcessPipeVisitReceipt
import Kernel.Proofs.ProcessPipeCallHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open Kernel.Spec Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem pipes (common : Receipts) (attr : ProcessPipeVisit.VisitAttribution)
    (transfer : ProcessPipeVisit.TransferReceipt) (fresh : FreshScalar)
    (retry : PipeRetry.ScalarRetry)
    (answer : ∀ {w e sig b}, Booted pin w e b → ProcessSwitch.AnswerReturns w e sig b) :
    Pipes := by
  intro w e sig b k n boot first cov
  have hist := ProcessPipeVisit.pipeHistory attr boot first cov (Receipts.journal common boot first cov)
  refine pipesOfAttempts hist ?_ ?_
  · intro i j l p wr lo hi call next number endpoint
    have pre := cov.mono (Nat.le_trans (Nat.le_of_lt next.order) hi)
    exact returnedAttempt fresh retry (answer boot) boot first (cov.mono hi) next
      (scalarIssue boot pre lo call number endpoint)
  intro t l p wr xs lt hi event
  have origin := hist.origin t (Nat.lt_of_lt_of_le lt hi) p wr xs event
  exact transfer boot first (cov.mono hi) lt event origin

end Kernel.Proofs.Direct.ProcessPipeCall
