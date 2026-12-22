import Harness.Proofs.ProcessTransportFormRange

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

def EntropySites : Prop :=
  ∀ {r : KernelRun} {k t : Nat}, Horizon r k t → ViewAt r k t →
    SiteRange r t 0x121f 0x12aa ∧ SiteRange r t 0x1615 0x1630

end JobChannel.HTTPS.Agent.ServiceElf.Transport
