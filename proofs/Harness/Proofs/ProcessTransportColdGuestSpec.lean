import Harness.Proofs.ProcessTransportColdSpec

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def ColdGuest : Prop :=
  ∀ {r : KernelRun} {k : Nat} {s : Slot.CPU}, Slot.ProcessLaunch.ServiceGuest r k s →
    ∃ u, CertWalk s u ∧ ColdMain r k s u

end JobChannel.HTTPS.Agent.ServiceElf.Transport
