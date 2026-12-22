import Harness.Proofs.ServiceWallTimeBody
import Harness.Proofs.ProcessTransportCursorJournal
import Harness.Proofs.ProcessTransportCursorForms

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.Headline.Transport (Socket)
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def WallTimeJournal : Prop :=
  ∀ {r : KernelRun} {start k n t : Nat} {cfg : FilterConfig} {z : Socket} {s : Slot.CPU},
    JournalLinked start r k n t cfg z s → Horizon r k t → ViewAt r k t →
    ExecutesForms r t → Secure.Point s 0xf8e 7 [stackTop s] →
    stackTop s = pcAt 0x1362 → gpr s 7 = 0 →
    (JournalQuiet r start t ∧ PostCalls r start t) ∨
    ∃ m u value, n < m ∧ JournalLinked start r k m t cfg z u ∧
      Secure.Wall.Result (physicalEnv r k t) s u value ∧ SameTransport s u

end JobChannel.HTTPS.Agent.ServiceElf.Transport
