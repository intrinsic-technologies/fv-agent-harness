import Harness.Proofs.ProcessServiceCalls

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.Runtime (large)
open JobChannel.Controller (Edition)

def ServiceCallsAtCut : Prop :=
  ∀ {r : KernelRun} {ed : Edition} {k t : Nat},
    PinnedRun r ed → Horizon r k t → FirstUser r.state k → ViewAt r k t →
    TlsLibraryContractAt r t → ExecutesForms r t → Dispatches r k t → SendReturns r t →
    ∀ j, k ≤ j → j < t → Call large r.state 0 j →
      nr r.state j ∈ [0, 1, 25, 32, 33, 34, 35, 36]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
