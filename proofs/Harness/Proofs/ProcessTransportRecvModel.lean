import Harness.Proofs.ProcessTransportRecvAck
import Harness.Proofs.ProcessTransportRecvPeer
import Harness.Proofs.ProcessTransportSendArgs
import Harness.Proofs.ProcessTransportCursorAccess
import Harness.Proofs.ProcessTransportCursorPreserve
import Harness.Proofs.Headline.TransportTracked

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Network Kernel.Spec.PacketFilter

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t : X86.State σ} {n : Nat} {vs : List Word}
    {z : Socket} {p : Peer} {cfg : FilterConfig}

def updateStamp (z : Socket) (p : Peer) : TCP.Stamp :=
  ⟨z.seed.port,z.frames.length,z.q.nxt.toNat,p.rcvNxt.toNat,16,p.window⟩

omit [Bindings] in
private theorem asWord (x : UInt32) : BitVec.ofNat 32 x.toNat = x.toBitVec := by
  change BitVec.ofNat 32 x.toBitVec.toNat = _
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem WindowCall.ready (h : WindowCall s t n vs)
    (reach : Reach cfg z) (sock : SocketAt s z) (online : z.phase = .online)
    (peer : PeerAt s p) (route : SendRoute s cfg) (access : GlobalAccess s) :
    SendArgs t (updateStamp z p) [] ∧ StampAt t (updateStamp z p) ∧
    SendRoute t cfg ∧ GlobalAccess t ∧ SocketAt t z ∧ PeerAt t p ∧
    Enabled z (.update p.rcvNxt p.window) := by
  have bottom : floor ≤ (stackPtr s).toNat - 8 := by
    have bound := h.frame.bank.free.low
    have size := h.depth
    omega
  have same := SameTransport.above h.delta (Nat.le_trans (by decide) bottom)
  have here := sock.preserve reach.tracked.valid.1 same
  have params := peer.preserve same
  refine ⟨?_,?_,route.keep h.delta (Nat.le_trans (by decide) bottom),
    access.keep h.delta,here,params,online⟩
  · apply SendArgs.empty
    · rw [dword,h.sequence]
      change ((memLoad s.external Global.snd_nxt 32).setWidth 64).setWidth 32 =
        BitVec.ofNat 32 z.q.nxt.toNat
      rw [(sock.queue online).nxt,asWord]
      simp
    · rw [dword,h.flags]
      rfl
    · exact h.length
  · refine ⟨here.port (by rw [online]; decide),here.tx,?_,params.size,params.window⟩
    rw [ite_eq_right (show (updateStamp z p).flags &&& 16 ≠ 0 by change (16 : UInt8) &&& 16 ≠ 0; decide)]
    change BitVec.ofNat 32 p.rcvNxt.toNat = memLoad t.external Global.rcv_nxt 32
    exact (asWord _).trans params.rcvNxt.symm

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
