import Harness.Proofs.ProcessTransportFormRange

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC2100

def Sites : Prop :=
  ∀ {r : KernelRun} {k t : Nat}, Horizon r k t → ViewAt r k t → SiteRange r t 0x2100 0x23aa

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC2100
