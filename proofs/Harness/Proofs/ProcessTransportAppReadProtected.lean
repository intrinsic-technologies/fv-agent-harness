import Harness.Proofs.ProcessTransportAppReadRegularClock
import Harness.Proofs.ProcessTransportAppReadRegularWalk
import Harness.Proofs.HighMainBootProtectReturn

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
theorem protectedClock : RegularClock :=
  regularClock (HighMain.protectedStubIn SiteScope.noFill)

theorem regularWalkOfTls (tls : TlsTraceOnline) : RegularWalk :=
  regularWalk protectedClock tls

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
