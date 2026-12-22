import Harness.Proofs.Guarantees.TokenReturn
import Harness.Proofs.AppWalkAssemble
import Harness.Proofs.HighHttpField
import Harness.Proofs.HighLinesEqual
import Harness.Proofs.HighLinesSize
import Harness.Proofs.HighMainCalls
import Harness.Proofs.HighMainFacts
import Harness.Proofs.HighMainFrame
import Harness.Proofs.HighMainRejectClosed
import Harness.Proofs.HighMainReplyFacts
import Harness.Proofs.HighPage
import Harness.Proofs.HighPageGuard
import Harness.Proofs.ProcessServiceCallsAssembly
import Harness.Proofs.ProcessTransportAppEntryTurn

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
open History.Machine (HighDeliver)
open _root_.Harness.Proofs.ProcessScrub (Observed)

theorem ofCalls (history : ServiceCalls) (entry : AppEntry.Start) (tail : Poll.TailReplay)
    (offline : OfflineCalls) (online : OnlineCalls) (buffer : BufferGuest)
    (deliver : HighDeliver) : ServiceRoute :=
  service coldStart (HighMain.boot HighMain.frame HighMain.calls HighPage.consume
    HighPage.guarded ServiceTrace.tokenReturnAtBoot)
    (HighMain.headerAtCut history)
    (postWalk entry AppEntry.turn tail offline online buffer
      (HighHttp.parser HighLines.equalWalk HighLines.sizeWalk) HighMain.postErasesAtCut)
    (HighMain.replyAtCut history deliver) (HighMain.rejectedAtCut history)

theorem ofObserved (trace : Observed) (entry : AppEntry.Start) (tail : Poll.TailReplay)
    (offline : OfflineCalls) (online : OnlineCalls) (buffer : BufferGuest)
    (deliver : HighDeliver) : ServiceRoute :=
  ofCalls (ServiceTrace.serviceCalls trace) entry tail offline online buffer deliver

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
