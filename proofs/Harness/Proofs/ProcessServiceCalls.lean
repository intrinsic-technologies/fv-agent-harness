import Harness.Proofs.ProcessTransportHighSysSpec
import Harness.Proofs.Headline.ProcessWireJoinRoute

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Controller (Edition)

def ServiceCalls : Prop :=
  ∀ {r : KernelRun} {ed : Edition} {k t : Nat},
    PinnedRun r ed → Horizon r k t → FirstUser r.state k → ViewAt r k t →
    TlsLibraryContractAt r t → ExecutesForms r t → Dispatches r k t → SendReturns r t →
    ∀ {j}, k ≤ j → j ≤ t → User r.state j 0 → HighSys.History r k j

end JobChannel.HTTPS.Agent.ServiceElf.Transport
