import Harness.Proofs.Guarantees.HttpRouteAssemble
import Harness.Proofs.Guarantees.HttpRouteReturn
import Harness.Proofs.Guarantees.OnlineHistoryDriver
import Harness.Proofs.Guarantees.OnlineHistoryTaken
import Harness.Proofs.Guarantees.ReplyHistoryRefill
import Harness.Proofs.AppWalkTest
import Harness.Proofs.HighHttpField
import Harness.Proofs.HighLinesEqual
import Harness.Proofs.HighLinesSize
import Harness.Proofs.HighMainRejectJournalFacts
import Harness.Proofs.HighMainRejectPost
import Harness.Proofs.ProcessAppSendJournalRun

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ServiceObservable.HttpRoute

open JobChannel.HTTPS.Agent.ServiceElf.Transport
open OnlineHistory

theorem runFromCalls (entry : AppEntry.StartJournal) (configure : ConfigureNetworkJournal)
    (offline : JournalOfflineCalls) (online : JournalOnlineCalls)
    (close : FinishCloseJournal) (buffer : BufferGuest) : PhysicalRun :=
  assemble entry configure offline online close buffer
    (AppSend.journalRun AppSend.journalWalk AppRead.journalClock online)
    (HighHttp.parser HighLines.equalWalk HighLines.sizeWalk) HighMain.postErasesAtCut

end Harness.Proofs.ServiceObservable.HttpRoute
