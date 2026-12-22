import Harness.Proofs.ProcessTransportFormRange

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3040

def Sites : Prop :=
  ∀ {r : KernelRun} {k t : Nat}, Horizon r k t → ViewAt r k t → SiteRange r t 0x3040 0x3350

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3040
