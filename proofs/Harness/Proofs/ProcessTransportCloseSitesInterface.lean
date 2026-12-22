import Harness.Proofs.ProcessTransportCursorSiteResult

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

def NetCloseSites : Prop :=
  ∀ {r : KernelRun} {k t i : Nat}, Horizon r k t → ViewAt r k t →
    0xba6 ≤ i → i < 0xc22 → ExecutesSite r t i

def FinishCloseSites : Prop :=
  ∀ {r : KernelRun} {k t i : Nat}, Horizon r k t → ViewAt r k t →
    0x1873 ≤ i → i < 0x1878 → ExecutesSite r t i

end JobChannel.HTTPS.Agent.ServiceElf.Transport
