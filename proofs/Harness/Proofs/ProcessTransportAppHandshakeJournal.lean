import Harness.Proofs.ProcessTransportAppHandshakeRoute
import Harness.Proofs.ProcessTransportCursorJournal
import Harness.Proofs.ProcessServiceCallsExit

set_option autoImplicit false
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)

def JournalWalk : Prop :=
  ∀ {r : KernelRun} {ed : JobChannel.Controller.Edition} {start k n t : Nat}
      {cfg : FilterConfig} {z : Socket} {s : Slot.CPU},
    PinnedRun r ed → Horizon r k t → ViewAt r k t → TlsLibraryContractAt r t →
    Main.bootKey r k ≠ none → ExecutesForms r t → Dispatches r k t →
    JournalLinked start r k n t cfg z s → Secure.Setup.State s 0x1568 → z.q.pending = [] →
    (gpr s 0 = 0xffffffff ∨
      (gpr s 0 = 0 ∧ CloseWait s cfg z ∧ memLoad s.external Global.state 32 = 2)) →
    (JournalQuiet r start t ∧ PostCallsExit r start t) ∨
    ∃ m y v ok, n < m ∧ JournalLinked start r k m t cfg y v ∧ Completed r k n m s v ok ∧
      (ok = true → tlsSetupBefore r (k+m+1) (k+n) [.handshake,.verify,.peer,.negotiated]) ∧
      ((gpr s 0 = 0xffffffff ∧ ok = false ∧ y = z ∧ v.external = s.external) ∨
       (gpr s 0 = 0 ∧ ∃ peer, JournalSession start r k m t cfg y peer v))

def JournalReturn : Prop :=
  ∀ {r : KernelRun} {start k n t : Nat} {cfg : FilterConfig} {z : Socket} {s root : Slot.CPU},
    Horizon r k t → ViewAt r k t → ExecutesForms r t → JournalLinked start r k n t cfg z s →
    Launch.Machine.Frame s 0x1604 0 [] → Binary.floor ≤ (stackPtr s + 24).toNat →
    Upper s (stackPtr s + 24) (Secure.startBank root (pcAt 0x1af5)) →
    (JournalQuiet r start t ∧ PostCalls r start t) ∨
    ∃ m v, n < m ∧ JournalLinked start r k m t cfg z v ∧
      Http.Cpu.At v 0x1af5 ∧ Kept root v ∧ stackPtr v = stackPtr s + 80 ∧
      v.external = s.external ∧ gpr v 0 = (dword s 3).setWidth 64

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
