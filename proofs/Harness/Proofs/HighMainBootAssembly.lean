import Harness.Proofs.HighMainBootProtected
import Harness.Proofs.HighMainBootTrace
import Harness.Proofs.HighMainFrame
import Harness.Proofs.HighMainCalls
import Harness.Proofs.HighPage
import Harness.Proofs.HighPageGuard
import Harness.Proofs.ProcessTransportColdThrough
import Harness.Proofs.ProcessServiceCallsAdvance
import Harness.Proofs.ProcessServiceCallsClockProof
import Harness.Proofs.ProcessScrubPhysical
import Harness.Proofs.ProcessScrubQuiet

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
open _root_.Harness.Proofs.ProcessScrub (CertQuiet protectedThrough)

theorem bootOfQuiet (quiet : CertQuiet) (token : HighMain.TokenReturn) : Boot :=
  boot (ColdTrace.beforePage coldTrace)
    (HighMain.bootPage HighMain.frame HighMain.calls HighPage.consume HighPage.guarded)
    (coldThrough advanceThrough quiet token)
    (HighMain.protectedBoot HighMain.protectedClock)
    (protectedThrough advanceThrough quiet) clockThrough

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
