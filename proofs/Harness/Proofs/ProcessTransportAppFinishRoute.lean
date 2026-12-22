import Harness.Proofs.ProcessTransportCursorForms
import Harness.Proofs.ProcessTransportCursorNetwork
import Harness.Proofs.ProcessTransportQueueProof
import Harness.Proofs.ServiceSecureFinish

set_option autoImplicit false
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

structure Done (s u : Slot.CPU) (z y : Socket) : Prop where
  ready : ReadyToStep u
  rip : u.RIP = pcAt 0x1b97
  sp : stackPtr u = stackPtr s + 8
  kept : Kept s u
  delta : Secure.Delta s u (stackPtr s).toNat
  scrub : memLoad s.external Secure.startedAddr 8 = 1 → Secure.Scrubbed u.external
  skip : memLoad s.external Secure.startedAddr 8 ≠ 1 → u.external = s.external ∧ y = z
  reuse : memLoad s.external Secure.startedAddr 8 = 1 →
    memLoad s.external Secure.connectedAddr 8 = 1 → SocketAt u y ∧ y.phase = .idle

def Walk : Prop :=
  ∀ {r : KernelRun} {ed : JobChannel.Controller.Edition} {k n t : Nat}
      {cfg : FilterConfig} {z : Socket} {s : Slot.CPU},
    PinnedRun r ed → Horizon r k t → FirstUser r.state k → ViewAt r k t →
    TlsLibraryContractAt r t → Main.bootKey r k ≠ none →
    ExecutesForms r t → Dispatches r k t → SendReturns r t →
    Linked r k n t cfg z s → Secure.Point s 0x181f 9 [pcAt 0x1b97] →
    Secure.globalEnd + 344 ≤ (stackPtr s).toNat →
    (memLoad s.external Secure.verifiedAddr 8 = 1 →
      memLoad s.external Secure.connectedAddr 8 = 1) →
    (memLoad s.external Secure.connectedAddr 8 = 1 →
      (∃ peer, Session r k n t cfg z peer s) ∧ QueueProof.Eligible r k n z s) →
    WireFromTls r t ∨ ∃ m y u, n < m ∧ Linked r k m t cfg y u ∧ Done s u z y

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
