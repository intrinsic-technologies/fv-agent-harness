import Harness.Proofs.ProcessTransportCursorForms
import Harness.Proofs.ProcessTransportCursorJournal
import Harness.Proofs.ProcessTransportRecvPhysical

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock
open Kernel.Spec.PacketFilter
open Kernel.Spec.Machine (stackTop)
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.Headline (bioArguments)
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def Journal : Prop :=
  ∀ {start : Nat} {r : KernelRun} {k n t : Nat} {cfg : FilterConfig}
    {s entry : Slot.CPU} {z : Socket} {p : Peer},
    Horizon r k t → ViewAt r k t → ExecutesForms r t →
    JournalLinked start r k n t cfg z s → z.phase = .online → Recv.NetworkAt s cfg z p →
    bioArguments entry s → Http.Cpu.At s 0x1685 → JournalTarget (stackTop s) →
    (JournalQuiet r start t ∧ PostCalls r start t) ∨
      ∃ m u z', n < m ∧ JournalLinked start r k m t cfg z' u ∧
        NoSend r (k+n) (k+m) ∧ Completed s u cfg z z'

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock
