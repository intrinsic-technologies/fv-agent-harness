import Harness.Proofs.Guarantees.ClosureLaunch
import Harness.Proofs.Guarantees.ClosurePipeHistory
import Harness.Proofs.Guarantees.ScheduledCoreProof
import Harness.Proofs.ProcessCoreDispatch
import Harness.Proofs.ProcessCoreLaunchPhysical
import Harness.Proofs.ProcessCoreTransfer
import Harness.Proofs.ProcessSlotController
import Kernel.Proofs.ProcessPipeCallJournalBoot
import Kernel.Proofs.ProcessSwitchScalarReturn

set_option autoImplicit false
namespace Harness.Proofs.Headline
open JobChannel.HTTPS.Agent Kernel.Proofs.Direct

theorem closeRequestsFromControllerExecution : CoreRequestsAtCuts := by
  have visits : ProcessLaunch.FreshVisits := closeLaunchAtBoot.2.2.1
  have scalars : ProcessSwitch.ScalarReturns := ProcessSwitch.ImageCuts.scalarReturns closeLaunchAtBoot.1
  have pipes : ProcessPipeCall.Pipes := bootPipeHistory.1
  exact closeControllerRequestsAtCuts (@visits) (@ProcessPipeCall.receipts _) (@scalars) (@pipes)
    ProcessCore.Sites.physicalControllerSites (@ProcessCore.controllerStartup)
    (@ProcessCore.transferVisits) (@ProcessCore.controllerDispatch)

end Harness.Proofs.Headline
