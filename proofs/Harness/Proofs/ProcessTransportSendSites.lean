import Harness.Proofs.ProcessTransportCursorSiteResult

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

def SendSites : Prop :=
  ∀ {r : KernelRun} {k t i : Nat}, Horizon r k t → ViewAt r k t →
    0x3f4 ≤ i → i < 0x75d → ExecutesSite r t i

def SendCallSites : Prop :=
  ∀ {r : KernelRun} {k t i : Nat}, Horizon r k t → ViewAt r k t →
    0xee6 ≤ i → i < 0xef7 → i ≠ 0xef3 → ExecutesSite r t i

end JobChannel.HTTPS.Agent.ServiceElf.Transport
