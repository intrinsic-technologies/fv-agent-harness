import Harness.Proofs.Guarantees.HttpRouteJournal
import Harness.Proofs.Guarantees.HttpRouteStart
import Harness.Proofs.Guarantees.ReplyHistoryTimer
import Harness.Proofs.AppWalkJournalStart
import Harness.Proofs.HighStrcmp
import Harness.Proofs.ProcessAppSendQuietSteps
import Harness.Proofs.ProcessTransportAppEntryJournalClock
import Harness.Proofs.ProcessTransportAppFinishJournalRun
import Harness.Proofs.ProcessTransportAppHandshakeJournalRun
import Harness.Proofs.ProcessTransportAppHandshakeJournalSteps
import Harness.Proofs.ProcessTransportAppReadJournalWalk

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ServiceObservable.HttpRoute

open JobChannel.HTTPS.Agent.ServiceElf.Transport

theorem assemble (entry : AppEntry.StartJournal) (configure : ConfigureNetworkJournal)
    (offline : JournalOfflineCalls) (online : JournalOnlineCalls)
    (close : FinishCloseJournal) (buffer : BufferGuest) (send : AppSend.JournalRun)
    (parse : HighHttp.Parser) (erase : HighMain.PostErases) : OnlineHistory.PhysicalRun := by
  have handshake : AppHandshake.JournalWalk :=
    AppHandshake.journalWalk AppSend.journalWalk AppSend.journalStep
      AppRead.journalClock online certStrcmpRet
  have start : AppWalk.SecureStartJournal :=
    AppWalk.secureStartJournal entry configure handshake (AppHandshake.journalReturn AppSend.journalWalk)
  have reads : AppRead.JournalWalk :=
    AppRead.journalWalk AppSend.journalStep AppRead.journalClock online
  have finish : AppFinish.JournalWalk :=
    AppFinish.journalWalk offline online AppRead.journalClock close
  intro r k n key run keyed m root caller s loop wire earlier post ready fresh
  refine physicalRun start (AppEntry.turnJournal AppRead.journalClock) buffer send
    ?_ erase finish run keyed post ready fresh
  intro env first ticks current present i z u visit input
  exact parserTrace parse reads current present visit input

end Harness.Proofs.ServiceObservable.HttpRoute
