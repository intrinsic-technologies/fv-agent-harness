import Harness.Proofs.Headline.TransportModel

set_option autoImplicit false
namespace Harness.Proofs.Headline.Transport

open JobChannel.Network.TCP Kernel.Spec.PacketFilter

theorem Reach.tracked {cfg : FilterConfig} {s : Socket} (reach : Reach cfg s) :
    Tracked (startSeq s.seed) s.input s.q s.frames.length := by
  induction reach with
  | initial => exact Tracked.start 1 0
  | @next s a _ _ ih =>
    have ctrl (rcv : UInt32) (win : UInt16) (fin : Bool) :
        let z := control cfg s rcv win fin
        Tracked (startSeq z.seed) z.input z.q z.frames.length := by
      simpa only [control,List.length_append,List.length_singleton] using ih.moreFrames
    cases a with
    | connect seed => exact Tracked.start (startSeq seed) s.frames.length
    | syn win =>
      simpa only [step,sendSyn,List.length_append,List.length_singleton] using ih.moreFrames
    | handshake rcv win | update rcv win => exact ctrl rcv win false
    | callback bs => exact ih.offer bs
    | copy n => exact ih.load n
    | send p =>
      simpa only [step,push,List.length_append,List.length_singleton] using
        ih.advance p.peerMss p.peerWnd
    | poll event =>
      cases event with
      | accepted ack => exact ih.ack ack
      | reply rcv win => exact ctrl rcv win false
      | timeout => exact ih.rewind
    | fin rcv win => exact ctrl rcv win true
    | close | silent => exact ih

end Harness.Proofs.Headline.Transport
