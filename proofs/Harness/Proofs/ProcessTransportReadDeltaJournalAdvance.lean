import Harness.Proofs.ProcessTransportCursorCalls
import Harness.Proofs.ProcessTransportCursorJournal
import Harness.Proofs.Guarantees.TlsJournalSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.PacketFilter
open Kernel.Spec.Machine (stackPtr stackTop)
open JobChannel.Controller (Edition)
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet TlsResumed)
open X86Proofs (ReadyToStep)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

inductive JournalProgress (r : KernelRun) (k i n t : Nat) (cfg : FilterConfig)
    (z : Socket) (f : SecureForeign) (s : Slot.CPU) : Prop where
  | cut (quiet : JournalQuiet r (i+1) t) (calls : PostCalls r (i+1) t)
  | returned {m : Nat} {u : Slot.CPU} (later : n < m)
      (link : JournalLinked (k+m) r k m t cfg z u) (same : SameTransport s u)
      (changes : LibraryChanges f s u (stackPtr (slotCpu r (i+1))).toNat)
      (ready : ReadyToStep u) (back : mbedReturn (slotCpu r (i+1)) (slotCpu r (k+m)))
      (result : mbedResult f (slotCpu r (i+1)) (slotCpu r (k+m)))
      (resume : TlsResumed r i (k+m-1)) (calls : PostCalls r (i+1) (k+m))
  | bio {m : Nat} {w : Slot.CPU} (later : n ≤ m) (live : InLibrary r k i (k+m) f)
      (capable : mbedBioCapable f)
      (link : JournalLinked (i+1) r k (m+1) t cfg z w) (same : SameTransport s w)
      (changes : LibraryChanges f s w (stackPtr (slotCpu r (i+1))).toNat)
      (args : bioArguments (slotCpu r (i+1)) w)
      (site : Http.Cpu.At w 0x1630 ∨ Http.Cpu.At w 0x1685)

def JournalAdvance : Prop :=
  ∀ {r : KernelRun} {ed : Edition} {k i n t : Nat} {cfg : FilterConfig}
    {z : Socket} {s : Slot.CPU} {f : SecureForeign},
    PinnedRun r ed → Horizon r k t → ViewAt r k t → TlsLibraryContractAt r t →
    ExecutesForms r t → JournalLinked (i+1) r k n t cfg z s → InLibrary r k i (k+n) f →
    ¬ CallbackSite (stackTop (slotCpu r (i+1))) →
    (mbedBioCapable f → JobChannel.Startup.Mapped ServiceElf.image s) →
    JournalProgress r k i n t cfg z f s

end JobChannel.HTTPS.Agent.ServiceElf.Transport
