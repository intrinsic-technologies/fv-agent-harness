import Harness.Proofs.ProcessTransportCursorForms
import Harness.Proofs.ProcessTransportCursorNetwork
import Harness.Proofs.ProcessTransportQueueProof
import Harness.Proofs.ServiceSecureReadBody

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure Result (s u : Slot.CPU) (bs : Bytes) : Prop where
  ready : ReadyToStep u
  rip : u.RIP = pcAt 0x2368
  sp : stackPtr u = stackPtr s + 8
  kept : Kept s u
  delta : Secure.ReadDelta s u (stackPtr s).toNat
  flags : Secure.SameFlags s u
  answer : gpr u 0 = if bs = [] then 0xffffffff else BitVec.ofNat 64 bs.length
  bound : bs.length ≤ 16384
  bytes : Resident u.external Secure.inBuf bs
  gated : bs ≠ [] → memLoad s.external Secure.verifiedAddr 8 = 1

def Walk : Prop :=
  ∀ {r : KernelRun} {ed : JobChannel.Controller.Edition} {k n t : Nat}
      {cfg : FilterConfig} {z : Socket} {peer : Peer} {s : Slot.CPU},
    PinnedRun r ed → Horizon r k t → FirstUser r.state k → ViewAt r k t →
    TlsLibraryContractAt r t → Main.bootKey r k ≠ none → ExecutesForms r t →
    Dispatches r k t → SendReturns r t →
    Session r k n t cfg z peer s → QueueProof.Clear z s →
    Secure.Point s 0x178d 11 [pcAt 0x2368] → gpr s 7 = Secure.inBuf → gpr s 6 = 16384 →
    WritableRange s Secure.inBuf 16384 →
    WireFromTls r t ∨ ∃ m y q v bs, n < m ∧ Session r k m t cfg y q v ∧
      QueueProof.Eligible r k m y v ∧ (bs ≠ [] → QueueProof.Clear y v) ∧
      y.prior = z.prior ∧ Result s v bs

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
