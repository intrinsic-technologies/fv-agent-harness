import Harness.Proofs.Guarantees.ClosureLaunch
import Harness.Proofs.ProcessServiceToken
import Kernel.Proofs.ProcessSwitchTokenReturn
import Kernel.Proofs.VisitTokenResult

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
open _root_.Harness.Proofs.Headline (closeLaunchAtBoot)
open _root_.Kernel.Proofs.Direct

theorem tokenReadsAtBoot : TokenReads := by
  intro r k j l first kj cov next call num mapped
  exact ProcessSwitch.ImageCuts.tokenReturn closeLaunchAtBoot.1 (bootPin r) first kj cov next
    (by rw [pin_eq_pinned]; exact call) num mapped SlotModel.TokenRow.receiptPlan

theorem tokenReturnAtBoot : HighMain.TokenReturn :=
  TokenReads.returned tokenReadsAtBoot

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
