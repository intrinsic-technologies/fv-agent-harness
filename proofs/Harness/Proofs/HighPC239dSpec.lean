import Harness.Proofs.ProcessTransportFormRange

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC239d

def Sites : Prop :=
  ∀ {r : KernelRun} {k t : Nat}, Horizon r k t → ViewAt r k t →
    SiteRange r t 0x23aa 0x2670

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC239d
