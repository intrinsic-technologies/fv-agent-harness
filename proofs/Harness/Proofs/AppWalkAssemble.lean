import Harness.Proofs.AppWalkSecure
import Harness.Proofs.AppWalkTest
import Harness.Proofs.HighHttpSession
import Harness.Proofs.HighLinesGetLine
import Harness.Proofs.HighMainBoot
import Harness.Proofs.HighMainClock
import Harness.Proofs.HighMainHeader
import Harness.Proofs.HighMainPost
import Harness.Proofs.HighStrcmp
import Harness.Proofs.ProcessAppSendSteps
import Harness.Proofs.ProcessAppSendWire
import Harness.Proofs.ProcessTransportAppFinishWire
import Harness.Proofs.ProcessTransportAppHandshakeReturn
import Harness.Proofs.ProcessTransportAppHandshakeWire
import Harness.Proofs.ProcessTransportAppReadClock
import Harness.Proofs.ProcessTransportAppReadWalk
import Harness.Proofs.ProcessTransportColdWalk
import Harness.Proofs.ServiceHighPostRun

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk

theorem postWalk (entry : AppEntry.Start) (turn : AppEntry.Turn)
    (tail : Poll.TailReplay) (offline : OfflineCalls) (online : OnlineCalls)
    (buffer : BufferGuest) (parse : HighHttp.Parser) (erase : HighMain.PostErases) :
    HighPost.Run := by
  have clock : AppRead.AppClock := AppRead.clock AppSend.unsentWalk
  have handshake : AppHandshake.Walk :=
    AppHandshake.walk AppSend.unsentWalk AppSend.unsentStep clock online certStrcmpRet
  have start : SecureStart :=
    secureStart entry tail handshake (AppHandshake.returnStart AppSend.unsentWalk)
  have reads : HighHttp.PhysicalReads := HighLines.physicalReads (AppRead.walk online)
  intro r ed k n t z root caller s loop wire pin horizon first view tls forms dispatch sends link rest post
  exact HighPost.run start turn buffer (AppSend.run clock online)
    (HighHttp.responseWalk parse reads) erase (AppFinish.walk offline online clock tail)
    pin horizon first view tls forms dispatch sends link rest post

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
