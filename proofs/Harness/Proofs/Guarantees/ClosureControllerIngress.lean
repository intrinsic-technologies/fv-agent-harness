import Harness.Proofs.Guarantees.ClosureController
import Harness.Proofs.Guarantees.ClosureOrdering

set_option autoImplicit false
namespace Harness.Proofs.Headline
open JobChannel.HTTPS.Agent Kernel.Proofs.Direct

theorem closeCommandOrderingWithController (history : ReplyHistory.Histories) : ProcessOrdering.Orders := by
  have visits : ProcessLaunch.FreshVisits := closeLaunchAtBoot.2.2.1
  have scalars : ProcessSwitch.ScalarReturns := ProcessSwitch.ImageCuts.scalarReturns closeLaunchAtBoot.1
  have pipes : ProcessPipeCall.Pipes := bootPipeHistory.1
  exact closeCommandOrdering (@visits) (@ProcessPipeCall.receipts _) (@scalars) (@pipes)
    ProcessCore.Sites.physicalControllerSites (@ProcessCore.controllerStartup)
    (@ProcessCore.transferVisits) (@ProcessCore.controllerDispatch) history

theorem closeProviderSilenceWithController (history : ReplyHistory.Histories) : ProcessOrdering.Silence :=
  ProcessOrdering.silence (closeCommandOrderingWithController history)

end Harness.Proofs.Headline
