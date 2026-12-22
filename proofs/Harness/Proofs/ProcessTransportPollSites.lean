import Harness.Proofs.ProcessTransportFormRange

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

def PollForms : Prop :=
  ∀ {r : KernelRun} {k t : Nat}, Horizon r k t → ViewAt r k t →
    SiteRange r t 0x75d 0x9e4 ∧ SiteRange r t 0x9e9 0xba6

def PollAvailableForms : Prop :=
  ∀ {r : KernelRun} {k t : Nat}, Horizon r k t → ViewAt r k t →
    SiteRange r t 0x12aa 0x12d6

end JobChannel.HTTPS.Agent.ServiceElf.Transport
