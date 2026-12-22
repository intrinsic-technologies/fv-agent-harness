import Harness.Proofs.ProcessTransportCursorOffers
import Harness.Proofs.ProcessTransportCursor

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Network.TCP (packet Stamp packet_size)

variable {cfg : FilterConfig} {z : Socket}

structure Segment (cfg : FilterConfig) (z : Socket)
    (a : _root_.Harness.Proofs.Headline.Transport.Action) (f : ByteArray) : Prop where
  enabled : Enabled z a
  internal : Internal a
  frames : (_root_.Harness.Proofs.Headline.Transport.step cfg z a).frames = z.frames ++ [f]
  low : 54 ≤ f.size
  high : f.size ≤ 1514

private theorem limits (cfg : FilterConfig) (h : Stamp) (bs : Bytes) (fit : h.size bs ≤ 1480) :
    54 ≤ (packet cfg h bs).size ∧ (packet cfg h bs).size ≤ 1514 := by
  rw [packet_size]
  unfold Stamp.size at *
  omega

theorem Segment.syn (phase : z.phase = .opening ∨ z.phase = .sentSyn) (win : UInt16) :
    Segment cfg z (.syn win) (sendSeg cfg z z.seed.sequence 0 2 win []) := by
  obtain ⟨lo,hi⟩ := limits cfg ⟨z.seed.port,z.frames.length,z.seed.sequence.toNat,0,2,win⟩ []
    (by unfold Stamp.size Stamp.options; split <;> decide)
  exact ⟨phase,trivial,rfl,lo,hi⟩

private theorem controlLimits (cfg : FilterConfig) (z : Socket) (ack : UInt32)
    (flag : UInt8) (win : UInt16) :
    54 ≤ (sendSeg cfg z z.q.nxt ack flag win []).size ∧
      (sendSeg cfg z z.q.nxt ack flag win []).size ≤ 1514 := by
  unfold sendSeg
  apply limits
  unfold Stamp.size Stamp.options
  split <;> decide

theorem Segment.handshake (phase : z.phase = .sentSyn) (ack : UInt32) (win : UInt16) :
    Segment cfg z (.handshake ack win) (sendSeg cfg z z.q.nxt ack 16 win []) := by
  obtain ⟨lo,hi⟩ := controlLimits cfg z ack 16 win
  exact ⟨phase,trivial,rfl,lo,hi⟩

theorem Segment.reply (phase : z.phase = .online) (ack : UInt32) (win : UInt16) :
    Segment cfg z (.poll (.reply ack win)) (sendSeg cfg z z.q.nxt ack 16 win []) := by
  obtain ⟨lo,hi⟩ := controlLimits cfg z ack 16 win
  exact ⟨phase,trivial,rfl,lo,hi⟩

theorem Segment.update (phase : z.phase = .online) (ack : UInt32) (win : UInt16) :
    Segment cfg z (.update ack win) (sendSeg cfg z z.q.nxt ack 16 win []) := by
  obtain ⟨lo,hi⟩ := controlLimits cfg z ack 16 win
  exact ⟨phase,trivial,rfl,lo,hi⟩

theorem Segment.fin (phase : z.phase = .online) (ack : UInt32) (win : UInt16) :
    Segment cfg z (.fin ack win) (sendSeg cfg z z.q.nxt ack 17 win []) := by
  obtain ⟨lo,hi⟩ := controlLimits cfg z ack 17 win
  exact ⟨phase,trivial,rfl,lo,hi⟩

theorem Segment.data (phase : z.phase = .online) (p : Peer)
    (positive : 0 < z.q.count p.peerMss p.peerWnd) :
    Segment cfg z (.send p)
      (sendSeg cfg z z.q.nxt p.rcvNxt 24 p.window (z.q.bytes p.peerMss p.peerWnd)) := by
  have fit : (z.q.bytes p.peerMss p.peerWnd).length ≤ 1460 := by
    rw [QueueAt.lengthBytes]
    unfold JobChannel.Network.TCP.Queue.count
    omega
  obtain ⟨lo,hi⟩ := limits cfg
    ⟨z.seed.port,z.frames.length,z.q.nxt.toNat,p.rcvNxt.toNat,24,p.window⟩
    (z.q.bytes p.peerMss p.peerWnd)
    (by
      unfold Stamp.size Stamp.options Stamp.syn
      simp only [show ((24 : UInt8) &&& 2 != 0) = false by decide, Bool.false_eq_true,
        ite_false, List.length_nil, Nat.add_zero]
      omega)
  exact ⟨⟨phase,positive⟩,trivial,rfl,lo,hi⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
