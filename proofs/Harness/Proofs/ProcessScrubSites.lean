import Harness.Proofs.ProcessTransportFormRange

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

def EraseSites : Prop :=
  ∀ {r : KernelRun} {k t : Nat}, Horizon r k t → ViewAt r k t →
    SiteRange r t 0x18cc 0x18e5

end JobChannel.HTTPS.Agent.ServiceElf.Transport
