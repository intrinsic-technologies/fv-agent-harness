import Harness.Proofs.ProcessAppSendPath
import Harness.Proofs.ProcessTransportQueueProofUnsent

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open QueueProof (Unsent)
open JobChannel.Startup (pcAt)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def UnsentStep : Prop :=
  ∀ {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z : Socket} {s u : Slot.CPU},
    Linked r k n t cfg z s → Horizon r k t → ViewAt r k t → ExecutesForms r t →
    ServiceStep s u → BeforeClose s.RIP → u.RIP ≠ pcAt 0x2a3 → u.RIP ≠ pcAt 0x1630 →
    WireFromTls r t ∨ ∃ m, n ≤ m ∧ Linked r k m t cfg z s ∧ Linked r k (m+1) t cfg z u ∧
      Unsent r (k+n) (k+m+1) ∧ (∀ i, u.RIP = pcAt i → serviceArrival r (k+m) i = true) ∧
      (r.state (k+m)).cpu.RIP = s.RIP

def UnsentWalk : Prop :=
  ∀ {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z : Socket} {s u : Slot.CPU},
    Linked r k n t cfg z s → Horizon r k t → ViewAt r k t → ExecutesForms r t →
    CleanWalk s u → BeforeClose s.RIP →
    WireFromTls r t ∨ ∃ m, n ≤ m ∧ Linked r k m t cfg z u ∧
      Unsent r (k+n) (k+m) ∧ (n = m → s = u)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
