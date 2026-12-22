import Harness.Proofs.ProcessTransportFormRange

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC4710

def Sites : Prop :=
  ∀ {r : KernelRun} {k t : Nat}, Horizon r k t → ViewAt r k t →
    SiteRange r t 0x4710 0x4991

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC4710
