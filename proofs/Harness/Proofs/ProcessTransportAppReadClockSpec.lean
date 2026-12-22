import Harness.Proofs.ProcessTransportQueueProofUnsent
import Harness.Proofs.ProcessTransportCursorForms
import Harness.Proofs.ProcessTransportCursorClock

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def AppClock : Prop :=
  ∀ {r : KernelRun} {k n t i j d : Nat} {cfg : FilterConfig} {z : Socket}
    {s x : Slot.CPU} {vs : List Word},
    Linked r k n t cfg z s → Horizon r k t → ViewAt r k t → ExecutesForms r t →
    Launch.Machine.Frame s i (d+6) vs → Pushed s x 0x164 (pcAt j) → ServiceStep s x →
    (pcAt j).toNat < 0x100100000 → SafeReturn (pcAt j) →
    WireFromTls r t ∨ ∃ m a b u value, n < m ∧ Linked r k m t cfg z u ∧
      (pcAt i ≠ pcAt 0x1863 → pcAt i ≠ pcAt 0x18cb → QueueProof.Unsent r (k+n) (k+m)) ∧
      ClockCall s x a j ∧ (physicalEnv r k t).syscall a b ∧ Clock.Response a b value ∧
      CertClockBack (physicalEnv r k t) s a b u j (d+6) vs value

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
