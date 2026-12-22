import Harness.Proofs.Guarantees.OnlineHistoryStages
import Harness.Proofs.Guarantees.OnlineHistoryTaken
import Harness.Proofs.Guarantees.OnlineHistorySent
import Harness.Proofs.Guarantees.OnlineHistoryRead
import Harness.Proofs.Guarantees.OnlineHistoryPost
import Harness.Proofs.Guarantees.OnlineHistoryGate
import Harness.Proofs.Guarantees.OnlineHistoryReply

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ServiceObservable.OnlineHistory

open JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport

theorem journalGate (walk : HighMain.JournalWalk) (clock : HighMain.RequestClock)
    (post : HighMain.RequestPost) (reject : HighMain.JournalRejected) : GateAtCuts :=
  gateAtCuts walk clock post admissionClock postArrival reject takenQuiet sentQuiet

theorem online (runs : RunsAtCuts) (boot : PhysicalBoot) (http : PhysicalPost)
    (walk : HighMain.JournalWalk) (read : HighMain.ReadJournal)
    (clock : HighMain.RequestClock) (post : HighMain.RequestPost)
    (reject : HighMain.JournalRejected) (cleanup : HighMain.JournalCleanup)
    (invoke : HighMain.ReplyCall) (result : HighMain.ReplyResult)
    (finish : HighMain.ReplyFinish) (deliver : History.Machine.HighDeliver)
    (write : HighMain.ReplyWriteJournal) : KeyedPath :=
  keyed runs boot
    (physicalHeader (physicalRead read) (physicalGate (journalGate walk clock post reject)))
    http (physicalReply (ordinary walk takenQuiet) takenQuiet invoke result finish deliver
      write reject cleanup)

end Harness.Proofs.ServiceObservable.OnlineHistory
