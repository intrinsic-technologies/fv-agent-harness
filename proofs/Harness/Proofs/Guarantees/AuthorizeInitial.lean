import Harness.Proofs.Guarantees.TokenReturn
import Harness.Proofs.Guarantees.AuthorizeStart
import Harness.Proofs.HighMainBoot
import Harness.Proofs.HighMainCalls
import Harness.Proofs.HighMainFrame
import Harness.Proofs.HighPage
import Harness.Proofs.HighPageGuard
import Harness.Proofs.ProcessSlotServiceLaunch

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Harness.Proofs.ServiceObservable.OnlineHistory

open JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport

theorem physicalStart : StartAtCuts := by
  have page : HighMain.BootPage :=
    @HighMain.bootPage HighMain.frame HighMain.calls HighPage.consume HighPage.guarded
  have boot : HighMain.BootClock := @HighMain.bootClock page HighMain.calls
  exact @startAtCuts Slot.ProcessLaunch.serviceStartup boot ServiceTrace.tokenReturnAtBoot

end Harness.Proofs.ServiceObservable.OnlineHistory
