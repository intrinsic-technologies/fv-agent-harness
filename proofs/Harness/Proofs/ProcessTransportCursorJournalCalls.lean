import Harness.Proofs.ProcessTransportCursorJournalCut
import Harness.Proofs.ProcessTransportCursorCalls
import Harness.Proofs.Guarantees.TlsJournalSpec

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.PacketFilter
open Kernel.Spec.Machine (stackTop)
open JobChannel.Controller (Edition)
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.ServiceObservable (TlsResumed)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def JournalOfflineCalls : Prop :=
  ∀ {r : KernelRun} {ed : Edition} {k n t : Nat} {cfg : FilterConfig}
    {z : Socket} {s : Slot.CPU} {f : SecureForeign},
    PinnedRun r ed → Horizon r k t → ViewAt r k t → TlsLibraryContractAt r t →
    ExecutesForms r t → JournalLinked (k+n+1) r k (n+1) t cfg z s →
    InLibrary r k (k+n) (k+n+1) f → ¬ CallbackSite (stackTop (slotCpu r (k+n+1))) →
    WithoutBio f → JournalCut r (k+n+1) t ∨
      ∃ m u, n+1 < m ∧ JournalLinked (k+m) r k m t cfg z u ∧ SameTransport s u ∧
        LibraryReturn f s u ∧ TlsResumed r (k+n) (k+m-1) ∧ PostCalls r (k+n+1) (k+m)

def JournalOnlineCalls : Prop :=
  ∀ {r : KernelRun} {ed : Edition} {k n t : Nat} {cfg : FilterConfig}
    {z : Socket} {p : Peer} {s : Slot.CPU} {f : SecureForeign},
    PinnedRun r ed → Horizon r k t → ViewAt r k t → TlsLibraryContractAt r t →
    ExecutesForms r t → JournalSession (k+n+1) r k (n+1) t cfg z p s →
    JobChannel.Startup.Mapped ServiceElf.image s →
    InLibrary r k (k+n) (k+n+1) f → ¬ CallbackSite (stackTop (slotCpu r (k+n+1))) →
    JournalCut r (k+n+1) t ∨
      ∃ m y q u, n+1 < m ∧ JournalSession (k+m) r k m t cfg y q u ∧
        y.prior = z.prior ∧ LibraryReturn f s u ∧
        TlsResumed r (k+n) (k+m-1) ∧ PostCalls r (k+n+1) (k+m)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
