import Harness.Proofs.ProcessTransportCursorJournal
import Harness.Proofs.ProcessTransportBioComplete

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def JournalSendBlock : Prop :=
  ∀ {start : Nat} {r : KernelRun} {k n t : Nat} {cfg : FilterConfig}
    {z : Socket} {peer : Peer} {s : Slot.CPU} {bs : Bytes},
    JournalSession start r k n t cfg z peer s →
    Horizon r k t → ViewAt r k t → Simulates r k t →
    Bio.Offered s bs → JournalTarget (stackTop s) → z.q.pending = [] →
    (JournalQuiet r start t ∧ PostCalls r start t) ∨
    ∃ m v y q, n < m ∧ JournalSession start r k m t cfg y q v ∧
      NoSend r (k+n) (k+m) ∧
      Bio.Completed (physicalEnv r k t) s v cfg (offer z bs) y bs []

end JobChannel.HTTPS.Agent.ServiceElf.Transport
