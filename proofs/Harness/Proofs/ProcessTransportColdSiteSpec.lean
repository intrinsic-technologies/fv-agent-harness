import Harness.Proofs.ProcessTransportCursorSplit

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

def ColdSite : Prop :=
  ∀ {r : KernelRun} {k t : Nat}, Horizon r k t → ViewAt r k t → ExecutesSite r t 0

end JobChannel.HTTPS.Agent.ServiceElf.Transport
