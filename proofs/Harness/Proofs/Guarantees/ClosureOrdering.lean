import Harness.Proofs.Guarantees.ScheduledCoreProof
import Harness.Proofs.ProcessOrderingIngress

set_option autoImplicit false
namespace Harness.Proofs.Headline

open JobChannel.HTTPS.Agent
open Kernel.Proofs.Direct

section
variable (visits : ProcessLaunch.FreshVisits) (logs : ProcessPipeCall.Receipts)
  (scalars : ProcessSwitch.ScalarReturns) (pipes : ProcessPipeCall.Pipes)
  (coverage : ProcessCore.ControllerSites) (startup : ProcessCore.ControllerStartup)
  (transfers : ProcessCore.ControllerTransfers) (dispatch : ProcessCore.ControllerDispatch)
  (history : ReplyHistory.Histories)
include visits logs scalars pipes coverage startup transfers dispatch history

theorem closeCommandOrdering : ProcessOrdering.Orders := by
  obtain ⟨forms, transport, sites⟩ := coverage
  refine ProcessOrdering.ordered ?_ history
  apply controllerAtCuts (pinnedSchedule visits logs scalars pipes)
  exact ProcessCore.assemble (forms := forms) visits transport sites
    (fun fresh trace elf tr supported => startup fresh trace elf tr supported)
    (fun trace tr supported => transfers trace tr supported) dispatch

end

end Harness.Proofs.Headline
