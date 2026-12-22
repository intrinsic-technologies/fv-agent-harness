import Harness.Proofs.AppWalkTrace
import Harness.Proofs.HighMainBootProtectReturn
import Harness.Proofs.HighStrcmpProtected
import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.ProcessTransportAppHandshakeTracePaths
import Harness.Proofs.ProcessTransportAppHandshakeTraceRun
import Harness.Proofs.ProcessTransportAppReadRegularClock

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk

theorem traceStartOfCalls (entry : AppEntry.StartThroughHistory) (configure : ConfigureThrough)
    (invoke : TlsTraceOnline) : TraceStart := by
  have clock : AppRead.RegularClock :=
    AppRead.regularClock (HighMain.protectedStubIn SiteScope.noFill)
  intro r k i t z s run lo hi atI reach keyed socket idle scrub addr point arg access write room sp base
  exact traceStart entry configure
    (AppHandshake.regularWalk clock invoke protectedStrcmpRet)
    AppHandshake.regularReturn
    run lo hi atI reach keyed socket idle scrub addr point arg access write room sp base

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
