import Harness.Proofs.Guarantees.ClosureLaunch
import Kernel.Proofs.BlockedOriginOtherProof
import Kernel.Proofs.ProcessBootPipes
import Kernel.Proofs.ProcessPipeUnselectedAtIssue
import Kernel.Proofs.ProcessPipeUnselectedAtPlan
import Kernel.Proofs.ProcessPipeUnselectedAtRetry
import Kernel.Proofs.ProcessPipeVectorFreshProof
import Kernel.Proofs.ProcessPipeVectorPlans

namespace Harness.Proofs.Headline
open Kernel.Spec.Guarantees Kernel.Proofs.Direct
set_option autoImplicit false
set_option maxRecDepth 8192

theorem bootPipeHistory : ProcessPipeCall.Pipes ∧ ClockCall.History := by
  obtain ⟨images, returns, _⟩ := closeLaunchAtBoot
  have answer : ∀ {w e sig b}, Booted pin w e b → ProcessSwitch.AnswerReturns w e sig b := by
    intro w e sig b _
    exact @returns w e sig b
  have vectors : ProcessPipeVector.VectorBound :=
    ProcessPipeVector.vectorBound ProcessPipeVector.vectorPlans PipeRetry.peerCarries
  exact (closeBootPipes images ProcessPipeCall.StrongUnselectedFresh.proved vectors
    PipeRetry.otherBound ProcessPipeCall.UnselectedPlan.proved
    ProcessPipeCall.StrongUnselectedRetry.proved answer).2

end Harness.Proofs.Headline
