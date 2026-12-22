import Harness.Proofs.ProcessTransportFormRange

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

def HandshakeSites : Prop :=
  ∀ {r : KernelRun} {k t : Nat}, Horizon r k t → ViewAt r k t →
    SiteRange r t 0x1568 0x1615

end JobChannel.HTTPS.Agent.ServiceElf.Transport
