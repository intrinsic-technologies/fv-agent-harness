import Harness.Proofs.ProcessTransportConnectWait
import Harness.Proofs.ProcessTransportCursorJournal
import Harness.Proofs.ProcessTransportCursorNetwork
import Harness.Proofs.ProcessTransportCursorForms
import Harness.Proofs.ServiceSecureSequence

set_option autoImplicit false
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter Kernel.Spec.PinnedKernel
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)
open JobChannel.Network.Fixture Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def ConfigureNetworkJournal : Prop :=
  ∀ {r : KernelRun} {start k n t : Nat} {z : Socket} {s : Slot.CPU} {nic : MacAddr},
    let cfg := { Harness.Spec.Deployment.destination.filter with nicMac := nic }
    JournalLinked start r k n t cfg z s →
    Horizon r k t → ViewAt r k t → ExecutesForms r t → SendReturns r t →
    Setup.State s 0x1519 → globalEnd + 336 ≤ (stackPtr s).toNat →
    Resident s.external accessAddr (mac nic) → SocketAt s z → z.phase = .idle →
    (JournalQuiet r start t ∧ PostCalls r start t) ∨ ∃ m v z', n < m ∧ JournalLinked start r k m t cfg z' v ∧
      Setup.Saved s v ∧ Setup.State v 0x1568 ∧
      z'.streams = z.streams ++ [[]] ∧ z'.q.pending = [] ∧
      (gpr v 0 = 0xffffffff ∨
       (gpr v 0 = 0 ∧ CloseWait v cfg z' ∧ memLoad v.external Global.state 32 = 2)) ∧
      (gpr v 0 = 0 → tlsSetupBefore r (k+m+1) (k+n) [.network,.connect])

def FinishCloseJournal : Prop :=
  ∀ {r : KernelRun} {start k n t d : Nat} {cfg : FilterConfig} {z : Socket}
      {s : Slot.CPU} {vs : List Word},
    JournalLinked start r k n t cfg z s →
    Horizon r k t → ViewAt r k t → ExecutesForms r t →
    Point s 0x1873 (d+1) vs → Slot.Backed s.external.ram →
    globalEnd + 320 ≤ (stackPtr s).toNat → CloseWait s cfg z →
    (JournalQuiet r start t ∧ PostCalls r start t) ∨ ∃ m v z', n < m ∧ JournalLinked start r k m t cfg z' v ∧
      ConnectionData v cfg z' ∧ z'.phase = .idle ∧
      z'.streams = z.streams ∧ z'.q.pending = z.q.pending ∧
      Point v 0x1878 (d+1) vs ∧ Delta s v (stackPtr s).toNat ∧ SameFlags s v ∧
      stackPtr v = stackPtr s ∧ Kept s v

end JobChannel.HTTPS.Agent.ServiceElf.Transport
