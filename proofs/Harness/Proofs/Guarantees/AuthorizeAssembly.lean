import Harness.Proofs.Guarantees.Authorize
import Harness.Proofs.Guarantees.AuthorizeKeyed
import Harness.Proofs.HighMainCalls
import Harness.Proofs.HighMainClock
import Harness.Proofs.HighMainPost
import Harness.Proofs.HighMainReplyResult
import Harness.Proofs.HighMainReplyFinish
import Harness.Proofs.ProcessHighDeliverFinished

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.Headline

open Harness.Proofs.ServiceObservable
open Harness.Proofs.ServiceObservable.OnlineHistory
open JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport

theorem keyedOfMain (runs : RunsAtCuts) (start : StartAtCuts)
    (reads : HighMain.ReadJournal) (post : PhysicalRun)
    (walk : HighMain.JournalWalk) (frame : HighMain.Frame)
    (admission : AdmitWalk) (deliver : History.Machine.HighDeliver)
    (write : HighMain.ReplyWriteJournal)
    (reject : HighMain.JournalRejected) (cleanup : HighMain.JournalCleanup) :
    KeyedPath :=
  keyedOfService runs start post walk reads
    (HighMain.requestClock frame HighMain.calls) (HighMain.requestPost HighMain.calls admission)
    reject cleanup (HighMain.replyCall HighMain.calls) HighMain.replyResult
    (HighMain.replyFinish HighMain.calls History.Machine.highFinished) deliver write

end Harness.Proofs.Headline
