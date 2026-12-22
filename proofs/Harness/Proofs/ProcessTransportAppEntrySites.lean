import Harness.Proofs.ProcessTransportFormRange

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

def AppEntrySites : Prop :=
  ∀ {r : KernelRun} {k t : Nat}, Horizon r k t → ViewAt r k t →
    SiteRange r t 0x12d6 0x13d4 ∧ SiteRange r t 0x13f8 0x1519

end JobChannel.HTTPS.Agent.ServiceElf.Transport
