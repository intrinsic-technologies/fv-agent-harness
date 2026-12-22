import Harness.Proofs.HighMainReply
import Harness.Proofs.HighMainReplyTrace
import Harness.Proofs.HighMainRejectClosed
import Harness.Proofs.HighMainWriteFacts
import Harness.Proofs.ProcessHighDeliverFinished
import Harness.Proofs.ProcessHighDeliverProtectedFinished

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open History.Machine (HighDeliver ProtectedDeliver highFinished protectedFinished)
open _root_.Harness.Proofs.ProcessScrub (ProtectedThrough AccessThrough)

theorem replyCallGuest : ReplyCall :=
  replyCall calls

theorem replyFinishGuest : ReplyFinish :=
  replyFinish calls highFinished

theorem replyAtCut (history : ServiceCalls) (deliver : HighDeliver) : Reply :=
  replyOfGuest replyCallGuest replyResult replyFinishGuest deliver
    (replyWriteOfCalls history cleanupAtCut) (rejectedAtCut history) cleanupAtCut

theorem replyAtTrace (walk : ProtectedThrough) (wipe : AccessThrough)
    (deliver : ProtectedDeliver) : ServiceTrace.Reply :=
  replyTrace protectedCalls deliver protectedFinished walk
    (replyWriteOfWalk walk (cleanupAtTrace walk wipe)) (rejectedAtTrace walk wipe)
    (cleanupAtTrace walk wipe)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
