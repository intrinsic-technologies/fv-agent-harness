import Harness.Proofs.ProcessTransportCursorScope
import Harness.Proofs.ProcessTransportCursorSplit

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

def AckForms : Prop :=
  ∀ {r : KernelRun} {k t : Nat}, Horizon r k t → ViewAt r k t →
    ∀ i, AckSite i → 0 < siteLength i → ExecutesSite r t i

end JobChannel.HTTPS.Agent.ServiceElf.Transport
