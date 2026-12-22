import Harness.Proofs.ProcessTransportFormRange

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

def AppFinishSites : Prop :=
  ∀ {r : KernelRun} {k t : Nat}, Horizon r k t → ViewAt r k t →
    SiteRange r t 0x181f 0x1873 ∧ SiteRange r t 0x1878 0x18cc

end JobChannel.HTTPS.Agent.ServiceElf.Transport
