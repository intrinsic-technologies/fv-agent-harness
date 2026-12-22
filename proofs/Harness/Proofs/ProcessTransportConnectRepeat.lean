import Harness.Proofs.ProcessTransportConnectRetire

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {z z' : Socket}

theorem Poll.Preserved.syn (cfg : FilterConfig) (z : Socket) (w : UInt16) (ok : Bool) :
    Poll.Preserved z (if ok then sendSyn cfg z w else z) := by
  cases ok <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem Poll.Preserved.fin (cfg : FilterConfig) (z : Socket) (peer : Peer) (ok : Bool) :
    Poll.Preserved z (if ok then _root_.Harness.Proofs.Headline.Transport.control cfg z
      peer.rcvNxt peer.window true else z) := by
  cases ok <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem Poll.Preserved.retire (same : Poll.Preserved z z') (online : z.phase = .online) :
    (netClose z').streams = z.streams ∧ (netClose z').q.pending = z.q.pending := by
  refine ⟨?_,same.pending⟩
  simp [Socket.streams,netClose,online,same.prior,same.input]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
