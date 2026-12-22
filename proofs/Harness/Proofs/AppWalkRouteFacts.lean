import Harness.Proofs.AppWalkFacts
import Harness.Proofs.ProcessTransportAppEntryStart
import Harness.Proofs.ServiceWallTimeLinked

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
open History.Machine (HighDeliver)
open _root_.Harness.Proofs.ProcessScrub (Observed)

theorem routeAtCuts (trace : Observed) (tail : Poll.TailReplay)
    (offline : OfflineCalls) (online : OnlineCalls) (buffer : BufferGuest)
    (deliver : HighDeliver) : ServiceRoute :=
  ofObserved trace (AppEntry.start offline wallTimeBody) tail offline online buffer deliver

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
