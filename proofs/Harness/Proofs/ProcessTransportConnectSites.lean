import Harness.Proofs.ProcessTransportFormRange

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

def ConnectSites : Prop :=
  ∀ {r : KernelRun} {k t : Nat}, Horizon r k t → ViewAt r k t →
    SiteRange r t 0x27d 0x3f4 ∧ SiteRange r t 0x1519 0x1568

end JobChannel.HTTPS.Agent.ServiceElf.Transport
