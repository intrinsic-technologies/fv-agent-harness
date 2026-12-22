import Harness.Proofs.ProcessTransportCursorForms
import Harness.Proofs.ProcessTransportCursorNetwork
import Harness.Proofs.ProcessTransportQueueProof
import Harness.Proofs.ServiceHttpResponseReturn

set_option autoImplicit false
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

structure Result (s u : Slot.CPU) (raw : Bytes) : Prop where
  ready : ReadyToStep u
  rip : u.RIP = pcAt 0x1bd6
  sp : stackPtr u = stackPtr s + 8
  kept : Kept s u
  delta : ResponseDelta s u (stackPtr s).toNat
  answer : dword u 0 = BitVec.ofNat 32 raw.length
  bytes : Resident u.external rawPtr raw
  bound : raw.length ≤ Http.bodyMax

def ResponseWalk : Prop :=
  ∀ {r : KernelRun} {ed : JobChannel.Controller.Edition} {k n t : Nat}
      {cfg : FilterConfig} {z : Socket} {peer : Peer} {s : Slot.CPU},
    PinnedRun r ed → Horizon r k t → ViewAt r k t → TlsLibraryContractAt r t →
    Main.bootKey r k ≠ none → ExecutesForms r t → Dispatches r k t → SendReturns r t →
    Session r k n t cfg z peer s → QueueProof.Clear z s →
    ResponseInput s (pcAt 0x1bd6) →
    WireFromTls r t ∨ ∃ m y q v raw, n < m ∧ Session r k m t cfg y q v ∧
      QueueProof.Eligible r k m y v ∧ y.prior = z.prior ∧ Result s v raw

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
