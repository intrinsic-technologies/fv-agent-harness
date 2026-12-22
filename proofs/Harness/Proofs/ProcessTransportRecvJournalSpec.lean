import Harness.Proofs.ProcessTransportCursorForms
import Harness.Proofs.ProcessTransportCursorJournalCut
import Harness.Proofs.ProcessTransportRecvPhysical

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def JournalReceive : Prop :=
  ∀ {start : Nat} {r : KernelRun} {k n t : Nat} {cfg : FilterConfig}
    {s : Slot.CPU} {z : Socket} {p : Peer} {vs : List Word},
    Input s (pcAt 0x16e4 :: vs) → Horizon r k t → ViewAt r k t →
    ExecutesForms r t → JournalLinked start r k n t cfg z s → z.phase = .online →
    NetworkAt s cfg z p →
    JournalCut r start t ∨ ∃ m u z', n < m ∧ JournalLinked start r k m t cfg z' u ∧
      Returned s u vs cfg z z' ∧ (Dead s → Dead u) ∧
      NoSend r (k+n) (k+m) ∧ Output s s u

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
