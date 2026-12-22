import Harness.Proofs.ProcessTransportRecvDrain
import Harness.Proofs.ProcessTransportRecvCopy
import Harness.Proofs.ProcessTransportCursorKeep
import Harness.Proofs.Headline.TransportTracked

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}

open _root_.Harness.Proofs.Headline.Transport
open Global

theorem Drained.peerAt {p : Peer} (d : Drained s t) (peer : PeerAt s p)
    (len : gpr s 0 = memLoad s.external rcv_len 64)
    (used : (gpr s 3).toNat ≤ (gpr s 0).toNat) :
    let free := 65536 - ((gpr s 0).toNat - (gpr s 3).toNat)
    PeerAt t {p with window := (min free 16384).toUInt16} := by
  have count : (memLoad t.external rcv_len 64).toNat =
      (gpr s 0).toNat - (gpr s 3).toNat := by
    rw [rcv_len,d.length,BitVec.toNat_sub_of_le used]
  refine ⟨(loadAcross (x := rcv_nxt) (bits := 32) d.changed (by decide)
    (.inr (by decide))).trans peer.rcvNxt,?_,?_,
    (loadAcross (x := peer_mss) (bits := 16) d.changed (by decide)
      (.inl (by decide))).trans peer.mss,peer.pos,peer.bound,
    (loadAcross (x := peer_wnd) (bits := 32) d.changed (by decide)
      (.inr (by decide))).trans peer.wnd⟩
  · rw [count,len]
    exact Nat.le_trans (Nat.sub_le _ _) peer.size
  · rw [count]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_right _ 16384) (by decide : 16384 < 65536))

theorem Drained.socketAt {z : Socket} {cfg : Kernel.Spec.PacketFilter.FilterConfig}
    (d : Drained s t) (reach : Reach cfg z) (h : SocketAt s z) : SocketAt t z :=
  h.keep reach.tracked.valid.1 d.changed (by decide)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
