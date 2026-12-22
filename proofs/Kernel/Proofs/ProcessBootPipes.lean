import Kernel.Proofs.BlockFrameCommons
import Kernel.Proofs.BlockedOriginScan
import Kernel.Proofs.ClockCall.Physical
import Kernel.Proofs.PipeRetryPeers
import Kernel.Proofs.PipeRetryRows
import Kernel.Proofs.ProcessPipeCallSleepBound
import Kernel.Proofs.ProcessPipeCallVisits
import Kernel.Proofs.ProcessPipeVectorFreshBound
import Kernel.Proofs.ProcessPipeVectorSleeping
import Kernel.Proofs.ProcessPipeVisitClose
import Kernel.Proofs.RestartComplete

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem closeBootPipes (images : ProcessSwitch.ImageCuts)
    (fresh : ProcessPipeCall.StrongUnselectedFresh)
    (vectors : ProcessPipeVector.VectorBound)
    (others : PipeRetry.OtherBound)
    (plan : ProcessPipeCall.UnselectedPlan)
    (retry : ProcessPipeCall.StrongUnselectedRetry)
    (answer : ∀ {w e sig b}, Booted pin w e b → ProcessSwitch.AnswerReturns w e sig b) :
    ProcessPipeCall.Receipts ∧ ProcessPipeCall.Pipes ∧ ClockCall.History := by
  have scalar : PipeRetry.FreshBound (fun n => n < 2) :=
    ProcessPipeCall.scalarFreshBound ProcessPipeCall.physicalFreshScalar
      fresh PipeRetry.peerCarries answer
  have parked : PipeRetry.SleepingPlan :=
    PipeRetry.sleepingPlan BlockFrame.blockedEndpoint PipeRetry.liftScalar
      ProcessPipeCall.receipts
  have history : ProcessPipeVector.HistoryWithKernel PipeRetry.Sleepers :=
    ProcessPipeVector.sleepingHistoryKernel
      (PipeRetry.sleepingVector BlockFrame.blockedEndpoint)
  have through : ProcessPipeVisit.VisitThrough :=
    ProcessPipeVisit.throughOfPlans scalar vectors others parked plan retry
      history ProcessPipeVisit.restartByUser ProcessPipeVisit.restartWithFrames
  have returns : PipeRetry.ScalarRetry :=
    PipeRetry.retryFromImages images BlockFrame.blockedEndpoint
      PipeRetry.liftScalar ProcessPipeCall.receipts
  refine ⟨?_, ?_, ClockCall.ofReturns answer⟩
  · intro w e sig b k n boot first cov
    exact ProcessPipeCall.receipts boot first cov
  · intro w e sig b k n boot first cov
    exact ProcessPipeCall.pipesOfVisits through returns answer boot first cov

end Kernel.Proofs.Direct
