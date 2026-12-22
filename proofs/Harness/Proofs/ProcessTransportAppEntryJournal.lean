import Harness.Proofs.ProcessServiceCallsExit
import Harness.Proofs.ProcessTransportAppEntrySpec
import Harness.Proofs.ProcessTransportCursorJournal

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline (PinnedRun TlsLibraryContractAt tlsSetupBefore)
open _root_.Harness.Spec.ServiceSecurity (SetupOp)
open _root_.Harness.Proofs.Headline.Transport (Socket)
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def beforeNetwork : List SetupOp :=
  [.arena, .stream, .config, .roots, .crypto, .defaults, .r1, .r4,
   .auth, .chain, .rng, .protocols, .setup, .hostname, .bio]

def TurnJournal : Prop :=
  ∀ {start : Nat} {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z : Socket} {s : Slot.CPU},
    Horizon r k t → ViewAt r k t → ExecutesForms r t →
    JournalLinked start r k n t cfg z s → Secure.Point s 0x12d6 7 [pcAt 0x1b00] →
    DataWritable s Secure.deadlineAddr 8 →
    (JournalQuiet r start t ∧ PostCalls r start t) ∨ ∃ m u value, n < m ∧ JournalLinked start r k m t cfg z u ∧
      Secure.Turned (physicalEnv r k t) s u value ∧ SameTransport s u

def StartJournal : Prop :=
  ∀ {start : Nat} {r : KernelRun} {ed : JobChannel.Controller.Edition} {k n t : Nat}
    {cfg : FilterConfig} {z : Socket} {s : Slot.CPU},
    PinnedRun r ed → Horizon r k t → ViewAt r k t → ExecutesForms r t → Dispatches r k t →
    TlsLibraryContractAt r t → Main.bootKey r k ≠ none → JournalLinked start r k n t cfg z s →
    SocketAt s z → z.phase = .idle →
    Secure.Point s 0x1325 17 [pcAt 0x1af5] → gpr s 7 = Secure.accessAddr →
    Secure.StartAccess s → WritableRange s (stackPtr s - 72) 6 →
    Secure.globalEnd + 408 ≤ (stackPtr s).toNat →
    (JournalQuiet r start t ∧ PostCallsExit r start t) ∨ ∃ m u, n < m ∧ JournalLinked start r k m t cfg z u ∧
      Handoff r k t s u ∧ (u.RIP = pcAt 0x1519 → tlsSetupBefore r (k+m+1) (k+n) beforeNetwork)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
