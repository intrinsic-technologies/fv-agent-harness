import Harness.Proofs.Headline.TransportModel
import Harness.Proofs.Broker.PutBlock

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.CoreTransfer JobChannel.Network.TCP
open _root_.Harness.Proofs.Headline.Transport

namespace Global

def net_err : Word := 0x10002e000
def peer_mss : Word := 0x10002e008
def lport : Word := 0x10002f298
def iss : Word := 0x10002f29c
def snd_len : Word := 0x10002f2a0
def rcv_len : Word := 0x10002f2a8
def rcv_head : Word := 0x10002f2b0
def peer_wnd : Word := 0x10002f2b8
def snd_nxt : Word := 0x10002f2bc
def snd_una : Word := 0x10002f2c0
def state : Word := 0x10002f2c4
def retries : Word := 0x10002f2c8
def rto_ns : Word := 0x10002f2d0
def net_stats : Word := 0x10002f2d8
def sndbuf : Word := 0x10002f320
def rcvbuf : Word := 0x10004f320
def txf : Word := 0x10005f320
def rcv_nxt : Word := 0x10005f90c
def rxf : Word := 0x10005f910
def rto_deadline : Word := 0x100060110

end Global

variable {σ : Type} [PhysicalMemory σ] {s t : X86.State σ} {q : Queue}

structure QueueAt (s : X86.State σ) (q : Queue) : Prop where
  una : memLoad s.external Global.snd_una 32 = q.una.toBitVec
  nxt : memLoad s.external Global.snd_nxt 32 = q.nxt.toBitVec
  len : memLoad s.external Global.snd_len 64 = BitVec.ofNat 64 q.buf.length
  buf : Resident s.external Global.sndbuf q.buf

structure PeerAt (s : X86.State σ) (p : Peer) : Prop where
  rcvNxt : memLoad s.external Global.rcv_nxt 32 = p.rcvNxt.toBitVec
  size : (memLoad s.external Global.rcv_len 64).toNat ≤ 65536
  window : p.window.toNat = min (65536 - (memLoad s.external Global.rcv_len 64).toNat) 16384
  mss : memLoad s.external Global.peer_mss 16 = p.peerMss.toBitVec
  pos : 0 < p.peerMss.toNat
  bound : p.peerMss.toNat ≤ 1460
  wnd : memLoad s.external Global.peer_wnd 32 = p.peerWnd.toBitVec.setWidth 32

def StateAt (s : X86.State σ) (phase : _root_.Harness.Proofs.Headline.Transport.Phase) : Prop :=
  let v := memLoad s.external Global.state 32
  match phase with
  | .idle => v = 0
  | .opening | .sentSyn => v = 1
  | .online => v = 2 ∨ v = 3 ∨ v = 4

structure SocketAt (s : X86.State σ) (sock : Socket) : Prop where
  tx : memLoad s.external Global.net_stats 64 = BitVec.ofNat 64 sock.frames.length
  state : StateAt s sock.phase
  port : sock.phase ≠ .idle → memLoad s.external Global.lport 16 = sock.seed.port.toBitVec
  iss : sock.phase ≠ .idle → memLoad s.external Global.iss 32 = sock.seed.sequence.toBitVec
  syn : sock.phase = .opening ∨ sock.phase = .sentSyn →
    QueueAt s (Queue.start sock.seed.sequence)
  queue : sock.phase = .online → QueueAt s sock.q

theorem QueueAt.offer (h : QueueAt s q) (bs : Bytes) : QueueAt s (q.offer bs) :=
  ⟨h.una,h.nxt,h.len,h.buf⟩

theorem QueueAt.drop (h : QueueAt s q) (n : Nat) (le : n ≤ q.buf.length) :
    Resident s.external (bump Global.sndbuf n) (q.buf.drop n) := by
  have split : Resident s.external Global.sndbuf (q.buf.take n ++ q.buf.drop n) := by
    rw [List.take_append_drop]
    exact h.buf
  simpa only [List.length_take, Nat.min_eq_left le] using split.tail

theorem QueueAt.bytes (h : QueueAt s q) (live : q.flight ≤ q.buf.length) (mss wnd : UInt16) :
    Resident s.external (bump Global.sndbuf q.flight) (q.bytes mss wnd) :=
  (h.drop _ live).take _

theorem QueueAt.lengthBytes (q : Queue) (mss wnd : UInt16) :
    (q.bytes mss wnd).length = q.count mss wnd := by
  rw [Queue.bytes,List.length_take,List.length_drop,Nat.min_eq_left]
  exact Nat.min_le_left _ _

end JobChannel.HTTPS.Agent.ServiceElf.Transport
