import Harness.Proofs.ProcessTransportCursorForms
import Harness.Proofs.ProcessTransportCursorNetwork
import Harness.Proofs.ProcessTransportCursorPreserve
import Harness.Proofs.ProcessTransportQueueProofUnsent
import Harness.Proofs.ServiceSecureOpening

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline (PinnedRun WireFromTls TlsLibraryContractAt)
open _root_.Harness.Proofs.Headline.Transport (Socket)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def Turn : Prop :=
  ∀ {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z : Socket} {s : Slot.CPU},
    Horizon r k t → ViewAt r k t → ExecutesForms r t → Dispatches r k t →
    Linked r k n t cfg z s → Secure.Point s 0x12d6 7 [pcAt 0x1b00] →
    DataWritable s Secure.deadlineAddr 8 →
    WireFromTls r t ∨ ∃ m u value, n < m ∧ Linked r k m t cfg z u ∧
      Secure.Turned (physicalEnv r k t) s u value ∧ SameTransport s u ∧
      QueueProof.Unsent r (k+n) (k+m)

def Handoff (r : KernelRun) (k t : Nat) (s u : Slot.CPU) : Prop :=
  ∃ a first, Secure.Setup.Opening (physicalEnv r k t) s a (pcAt 0x1af5) first ∧
    Secure.StartDelta a u ((stackPtr a).toNat + 24) ∧ stackPtr u = stackPtr a ∧
    SameTransport s u ∧ Secure.globalEnd + 336 ≤ (stackPtr u).toNat ∧
    memLoad u.external Secure.verifiedAddr 8 = memLoad s.external Secure.verifiedAddr 8 ∧
    memLoad u.external Secure.connectedAddr 8 = memLoad s.external Secure.connectedAddr 8 ∧
    ((Secure.Setup.State u 0x1604 ∧
      (memLoad u.external Secure.startedAddr 8 = 1 ∨
        (Secure.SameFlags s u ∧ (Secure.ZeroArena s.external → Secure.ZeroArena u.external)))) ∨
     (Secure.Setup.State u 0x1519 ∧ memLoad u.external Secure.startedAddr 8 = 1))

def Start : Prop :=
  ∀ {r : KernelRun} {ed : JobChannel.Controller.Edition} {k n t : Nat} {cfg : FilterConfig}
    {z : Socket} {s : Slot.CPU},
    PinnedRun r ed → Horizon r k t → ViewAt r k t → ExecutesForms r t → Dispatches r k t →
    TlsLibraryContractAt r t → Main.bootKey r k ≠ none → Linked r k n t cfg z s →
    SocketAt s z → z.phase = .idle →
    Secure.Point s 0x1325 17 [pcAt 0x1af5] → gpr s 7 = Secure.accessAddr →
    Secure.StartAccess s → WritableRange s (stackPtr s - 72) 6 →
    Secure.globalEnd + 408 ≤ (stackPtr s).toNat →
    WireFromTls r t ∨ ∃ m u, n < m ∧ Linked r k m t cfg z u ∧ Handoff r k t s u

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
