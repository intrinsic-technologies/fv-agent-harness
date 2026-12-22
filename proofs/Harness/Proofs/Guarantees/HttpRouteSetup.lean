import Harness.Proofs.Guarantees.HttpRouteClosed
import Harness.Proofs.ProcessTransportAppEntryJournalStart
import Harness.Proofs.ProcessTransportBufferGuestUdec
import Harness.Proofs.ProcessTransportInitRun
import Harness.Proofs.ServiceWallTimeJournalProof

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ServiceObservable.HttpRoute

open JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.HTTPS.Agent.ServiceElf.Buffer.Certified (bufferGuest)

theorem runFromJournal (configure : ConfigureNetworkJournal) (offline : JournalOfflineCalls)
    (online : JournalOnlineCalls) (close : FinishCloseJournal) : OnlineHistory.PhysicalRun :=
  runFromCalls (AppEntry.startJournal AppRead.journalClock wallTimeJournal AppSend.journalWalk
    offline Init.sequenceJournal) configure offline online close bufferGuest

end Harness.Proofs.ServiceObservable.HttpRoute
