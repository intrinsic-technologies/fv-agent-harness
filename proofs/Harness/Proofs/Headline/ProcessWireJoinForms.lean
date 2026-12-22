import Harness.Proofs.ProcessTransportCursorForms

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

def ServiceForms : Prop :=
  ∀ {r : KernelRun} {k t : Nat}, Horizon r k t → ViewAt r k t → ExecutesForms r t

end JobChannel.HTTPS.Agent.ServiceElf.Transport
