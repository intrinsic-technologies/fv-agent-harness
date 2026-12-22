import Harness.Proofs.ProcessTransportCursorSplit

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

def SendBlockSites : Prop :=
  ∀ {r : KernelRun} {k t i : Nat}, Horizon r k t → ViewAt r k t →
    0x1630 ≤ i → i < 0x1685 → ExecutesSite r t i

end JobChannel.HTTPS.Agent.ServiceElf.Transport
