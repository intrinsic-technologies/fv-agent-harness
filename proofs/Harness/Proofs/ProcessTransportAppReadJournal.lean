import Harness.Proofs.ProcessTransportAppReadRoute
import Harness.Proofs.Guarantees.HttpRouteRead
import Harness.Proofs.Guarantees.ReplyHistoryJoined
import Harness.Proofs.ProcessTransportCursorJournal

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ServiceObservable.HttpRoute (ReadSpan)
open _root_.Harness.Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def JournalWalk : Prop :=
  ∀ {r : KernelRun} {ed : JobChannel.Controller.Edition} {k n t : Nat}
      {cfg : FilterConfig} {z : Socket} {peer : Peer} {s : Slot.CPU},
    PinnedRun r ed → Horizon r k t → FirstUser r.state k → ViewAt r k t →
    TlsLibraryContractAt r t → Main.bootKey r k ≠ none → ExecutesForms r t →
    JournalSession (k+n) r k n t cfg z peer s →
    Secure.Point s 0x178d 11 [pcAt 0x2368] → gpr s 7 = Secure.inBuf → gpr s 6 = 16384 →
    WritableRange s Secure.inBuf 16384 →
    (∃ ds, ReadSpan r (k+n) t ds ∧ PostCalls r (k+n) t) ∨
      ∃ m y q v bs ds, n < m ∧ JournalSession (k+m) r k m t cfg y q v ∧
        y.prior = z.prior ∧ Result s v bs ∧ ReadSpan r (k+n) (k+m) ds ∧
        ReplyHistory.Joined r (k+n) (k+m) [bs] ds ∧ PostCalls r (k+n) (k+m)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
