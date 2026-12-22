import Harness.Proofs.Guarantees.AuthorizeBoot
import Harness.Proofs.Guarantees.HttpRouteReturn
import Harness.Proofs.Guarantees.OnlineHistoryPhysical
import Harness.Proofs.AppWalkTest
import Harness.Proofs.Headline.Failures

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ServiceObservable.OnlineHistory

open JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport

theorem keyedOfService (runs : RunsAtCuts) (start : StartAtCuts)
    (post : PhysicalRun) (walk : HighMain.JournalWalk) (reads : HighMain.ReadJournal)
    (clock : HighMain.RequestClock) (request : HighMain.RequestPost)
    (reject : HighMain.JournalRejected) (cleanup : HighMain.JournalCleanup)
    (invoke : HighMain.ReplyCall) (result : HighMain.ReplyResult)
    (finish : HighMain.ReplyFinish) (deliver : History.Machine.HighDeliver)
    (write : HighMain.ReplyWriteJournal) : KeyedPath := by
  have steps : Ordinary := @ordinary walk takenQuiet
  have send : PhysicalPost := by
    refine @HttpRoute.postOfRun post AppWalk.testPath steps reject takenQuiet ?_
    intro pre used
    have empty := Http.Cpu.FailedRefill.none pre used
    exact ⟨(Http.Cpu.FailedRefill.unchanged pre).trans empty,empty⟩
  exact online runs (physicalBoot start takenQuiet) send walk reads clock request
    reject cleanup invoke result finish deliver write

end Harness.Proofs.ServiceObservable.OnlineHistory
