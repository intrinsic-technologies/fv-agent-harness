import Harness.Proofs.ProcessTransportReadDeltaNetwork
import Harness.Proofs.ProcessTransportCursorJournal

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.Headline.Transport
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def JournalFreshOffer : Prop :=
  ∀ {start : Nat} {r : KernelRun} {k n t : Nat} {cfg : FilterConfig}
    {z : Socket} {p : Peer} {s : Slot.CPU},
    JournalSession start r k n t cfg z p s →
      ∃ input, JournalSession start r k n t cfg (journalSocket z input) p s

end JobChannel.HTTPS.Agent.ServiceElf.Transport
