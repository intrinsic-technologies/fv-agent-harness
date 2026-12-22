import Harness.Proofs.ProcessTransportFormRange

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC1bda

def Sites : Prop :=
  ∀ {r : KernelRun} {k t : Nat}, Horizon r k t → ViewAt r k t →
    SiteRange r t 0x1bda 0x1e70

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC1bda
