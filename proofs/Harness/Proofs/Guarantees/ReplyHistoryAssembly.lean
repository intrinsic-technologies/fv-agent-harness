import Harness.Proofs.Guarantees.ReplyHistoryDelivery
import Harness.Proofs.Guarantees.OnlineHistoryPhysical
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

namespace Harness.Proofs.ReplyHistory
open Harness.Spec.Headline
open Harness.Proofs.ServiceObservable.OnlineHistory
open JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport

theorem ofService (runs : RunsAtCuts) (start : StartAtCuts) (reads : HighMain.ReadJournal)
    (post : PhysicalRun) (walk : HighMain.JournalWalk) (step : HighMain.JournalStep)
    (frame : HighMain.Frame) (admission : AdmitWalk) (normal : History.Machine.HighDeliver)
    (located : History.Machine.HighDeliverLocated)
    (writer : HighMain.ReplyWriteJournal) (reject : HighMain.JournalRejected)
    (cleanup : HighMain.JournalCleanup) : LocatedHistories historyCheck := by
  have gate : GateAtCuts := journalGate walk (HighMain.requestClock frame HighMain.calls)
    (HighMain.requestPost HighMain.calls admission) reject
  have delivered : Delivery historyCheck :=
    delivery walk step sentQuiet takenQuiet (HighMain.replyCall HighMain.calls)
      HighMain.replyResult (HighMain.replyFinish HighMain.calls History.Machine.highFinished)
      normal located writer reject cleanup
  exact histories runs start reads gate post sentQuiet takenQuiet failedRead
    (postBranch historyCheck step reject sentQuiet) delivered

end Harness.Proofs.ReplyHistory
