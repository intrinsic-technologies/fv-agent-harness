import Harness.Proofs.ProcessTransportColdSpec

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open JobChannel.Startup (pcAt)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def ColdTrace : Prop :=
  ∀ {r : KernelRun} {k : Nat} {s : Slot.CPU}, Slot.ProcessLaunch.ServiceGuest r k s →
    ∃ u, ColdMain r k s u ∧ ∃ a b c d : Slot.CPU,
      CertStep s a ∧ a.RIP = pcAt 1 ∧ CertStep a b ∧ b.RIP = pcAt 5 ∧
      CertStep b c ∧ c.RIP = pcAt 0xa ∧ CertStep c d ∧ d.RIP = pcAt 0xe ∧ CertStep d u

end JobChannel.HTTPS.Agent.ServiceElf.Transport
