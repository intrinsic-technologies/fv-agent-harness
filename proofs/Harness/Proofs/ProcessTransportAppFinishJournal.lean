import Harness.Proofs.ProcessTransportAppFinishRoute
import Harness.Proofs.ProcessTransportCursorJournal

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def JournalWalk : Prop :=
  ∀ {start : Nat} {r : KernelRun} {ed : JobChannel.Controller.Edition} {k n t : Nat}
      {cfg : FilterConfig} {z : Socket} {s : Slot.CPU},
    PinnedRun r ed → Horizon r k t → FirstUser r.state k → ViewAt r k t →
    TlsLibraryContractAt r t → Main.bootKey r k ≠ none →
    ExecutesForms r t → Dispatches r k t →
    JournalLinked start r k n t cfg z s → Secure.Point s 0x181f 9 [pcAt 0x1b97] →
    Secure.globalEnd + 344 ≤ (stackPtr s).toNat →
    (memLoad s.external Secure.verifiedAddr 8 = 1 →
      memLoad s.external Secure.connectedAddr 8 = 1) →
    (memLoad s.external Secure.connectedAddr 8 = 1 →
      ∃ peer, JournalSession start r k n t cfg z peer s) →
    (JournalQuiet r start t ∧ PostCalls r start t) ∨ ∃ m y u, n < m ∧
      JournalLinked start r k m t cfg y u ∧ Done s u z y

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
