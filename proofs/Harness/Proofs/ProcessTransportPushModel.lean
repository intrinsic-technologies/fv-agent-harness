import Harness.Proofs.ProcessTransportSendResult
import Harness.Proofs.ProcessTransportCursorKeep
import Harness.Proofs.ProcessTransportCursorPeer
import Harness.Proofs.Headline.TransportTracked

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1300000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Network.TCP Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.Headline.Transport (Socket Peer Reach)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {cfg : FilterConfig} {z : Socket}
    {peer : Peer} {ok : Bool} {j : Nat} {vs : List Word}

def Push.staged (cfg : FilterConfig) (z : Socket) (p : Peer) : Socket :=
  { z with frames := (_root_.Harness.Proofs.Headline.Transport.push cfg z p).frames }

theorem SendResult.data (h : SendResult s t j vs cfg ok)
    (reach : Reach cfg z) (sock : SocketAt s z) (online : z.phase = .online) (p : Peer) :
    SocketAt t (if ok then Push.staged cfg z p else z) := by
  have active : z.phase ≠ .idle := by rw [online]; decide
  have port := h.port.trans (sock.port active)
  have iss := h.iss.trans (sock.iss active)
  have queue := h.queue reach.tracked.valid.1 (sock.queue online)
  have state : StateAt t z.phase := by
    unfold StateAt
    rw [h.state]
    cases ok
    · rw [online]; exact .inr (.inr rfl)
    · exact sock.state
  have syn : ¬(z.phase = .opening ∨ z.phase = .sentSyn) := by rw [online]; decide
  have tx := h.tx
  rw [sock.tx] at tx
  cases ok
  · change SocketAt t z
    exact ⟨tx,state,fun _ => port,fun _ => iss,fun bad => (syn bad).elim,fun _ => queue⟩
  · change SocketAt t (Push.staged cfg z p)
    refine ⟨?_,state,fun _ => port,fun _ => iss,fun bad => (syn bad).elim,fun _ => queue⟩
    change memLoad t.external Global.net_stats 64 = BitVec.ofNat 64 z.frames.length + 1 at tx
    simp only [Push.staged,_root_.Harness.Proofs.Headline.Transport.push,
      List.length_append,List.length_cons,List.length_nil]
    exact tx.trans (BitVec.ofNat_add z.frames.length 1).symm

theorem Push.committed (before : SocketAt s (Push.staged cfg z peer))
    (online : z.phase = .online)
    (d : Binary.Change s t Global.snd_nxt.toNat (Global.snd_nxt.toNat+4))
    (qa : QueueAt t (z.q.advance peer.peerMss peer.peerWnd)) :
    SocketAt t (_root_.Harness.Proofs.Headline.Transport.push cfg z peer) := by
  have syn : ¬(z.phase = .opening ∨ z.phase = .sentSyn) := by rw [online]; decide
  refine ⟨(loadAcross (x := Global.net_stats) (bits := 64) d (by decide) (by decide)).trans before.tx,
    ?_,fun a => (loadAcross (x := Global.lport) (bits := 16) d (by decide) (by decide)).trans
      (before.port a),fun a => (loadAcross (x := Global.iss) (bits := 32) d (by decide)
      (by decide)).trans (before.iss a),fun bad => (syn bad).elim,fun _ => qa⟩
  unfold StateAt
  rw [loadAcross (x := Global.state) (bits := 32) d (by decide) (by decide)]
  exact before.state

end JobChannel.HTTPS.Agent.ServiceElf.Transport
