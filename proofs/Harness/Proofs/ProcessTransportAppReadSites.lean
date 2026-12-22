import Harness.Proofs.ProcessTransportFormRange

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

def AppReadSites : Prop :=
  ∀ {r : KernelRun} {k t : Nat}, Horizon r k t → ViewAt r k t →
    SiteRange r t 0x178d 0x181f

end JobChannel.HTTPS.Agent.ServiceElf.Transport
