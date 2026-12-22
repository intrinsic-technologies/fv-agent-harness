import Harness.Proofs.ProcessTransportInitSequence
import Harness.Proofs.ProcessTransportCursorJournal

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline (tlsSetupBefore)
open _root_.Harness.Proofs.Headline.Transport (Socket)
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def SequenceJournal : Prop :=
  ∀ {start : Nat} {r : KernelRun} {k n t : Nat} {cfg : FilterConfig}
    {z : Socket} {s : Slot.CPU},
    Secure.Setup.State s 0x13d4 → Horizon r k t → ViewAt r k t → ExecutesForms r t →
    JournalLinked start r k n t cfg z s →
    (JournalQuiet r start t ∧ PostCalls r start t) ∨ ∃ m u, n < m ∧ JournalLinked start r k m t cfg z u ∧
      Stage s u 0x13f8 ∧ tlsSetupBefore r (k+m+1) (k+n) [.stream,.config,.roots]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
