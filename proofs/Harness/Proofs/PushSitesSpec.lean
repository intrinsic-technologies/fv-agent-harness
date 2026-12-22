import Harness.Proofs.ProcessTransportCursorSiteResult

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

def PushSite : Prop :=
  ∀ {r : KernelRun} {k t i : Nat}, Horizon r k t → ViewAt r k t →
    0xceb ≤ i → i < 0xddc → ExecutesSite r t i

end JobChannel.HTTPS.Agent.ServiceElf.Transport
