import Harness.Proofs.ProcessTransportCursorSegment
import Harness.Proofs.ProcessTransportRecvModel

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Harness.Proofs.Headline.Transport
open JobChannel.Network.TCP Kernel.Spec.PacketFilter

theorem Reach.synStart {cfg : FilterConfig} {z : Socket} (reach : Reach cfg z) :
    z.phase = .opening ∨ z.phase = .sentSyn → z.q = Queue.start (startSeq z.seed) := by
  induction reach with
  | initial => simp
  | @next s a _ enabled ih =>
    cases a with
    | connect seed => intro _; rfl
    | syn win => intro _; exact ih enabled
    | silent => exact ih
    | handshake ack win | update ack win | fin ack win =>
      simp [step,control,xportRecv]
    | close => simp [step,netClose]
    | callback bytes | copy bytes =>
      change s.phase = .online at enabled
      simp [step,offer,xportSend,enabled]
    | send peer =>
      have online : s.phase = .online := enabled.1
      simp [step,push,online]
    | poll e =>
      change s.phase = .online at enabled
      cases e <;> simp [step,pollOnce,onAck,control,enabled]

end Harness.Proofs.Headline.Transport

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Network.TCP Kernel.Spec.PacketFilter
open JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

def replyAction (z : Socket) (p : Peer) : _root_.Harness.Proofs.Headline.Transport.Action :=
  if z.phase = .sentSyn then .handshake p.rcvNxt p.window else .poll (.reply p.rcvNxt p.window)

theorem replySegment {cfg : FilterConfig} {z : Socket} (p : Peer)
    (phase : z.phase = .sentSyn ∨ z.phase = .online) :
    Segment cfg z (replyAction z p) (packet cfg (Recv.updateStamp z p) []) := by
  unfold replyAction
  split
  · exact .handshake (by assumption) _ _
  · exact .reply (phase.resolve_left (by assumption)) _ _

theorem replyStep (cfg : FilterConfig) (z : Socket) (p : Peer) :
    _root_.Harness.Proofs.Headline.Transport.step cfg z (replyAction z p) =
      _root_.Harness.Proofs.Headline.Transport.control cfg z p.rcvNxt p.window false := by
  unfold replyAction
  split <;> rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
