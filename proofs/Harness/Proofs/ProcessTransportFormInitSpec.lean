import Harness.Proofs.ProcessTransportCursorSplit

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

def InitCallsCoverage : Prop :=
  ∀ {r : KernelRun} {k t i : Nat}, Horizon r k t → ViewAt r k t →
    0x13d4 ≤ i → i < 0x13f8 → ExecutesSite r t i

def InitStreamCoverage : Prop :=
  ∀ {r : KernelRun} {k t i : Nat}, Horizon r k t → ViewAt r k t →
    0x1ebaa ≤ i → i < 0x1ebbb → ExecutesSite r t i

def InitConfigCoverage : Prop :=
  ∀ {r : KernelRun} {k t i : Nat}, Horizon r k t → ViewAt r k t →
    0x1f26f ≤ i → i < 0x1f280 → ExecutesSite r t i

def InitRootsCoverage : Prop :=
  ∀ {r : KernelRun} {k t i : Nat}, Horizon r k t → ViewAt r k t →
    0x260f5 ≤ i → i < 0x26106 → ExecutesSite r t i

end JobChannel.HTTPS.Agent.ServiceElf.Transport
