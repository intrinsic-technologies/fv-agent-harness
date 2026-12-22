import Harness.Proofs.ProcessCoreAssembly
import Harness.Proofs.ProcessCoreLaunch
import Harness.Proofs.ProcessCoreSites
import Harness.Proofs.ProcessCoreTransferSpec
import Harness.Proofs.ProcessCoreRequests
import Harness.Proofs.Guarantees.ScheduledCore
import Harness.Proofs.ProcessCoreEmissions
import Harness.Proofs.ProcessCoreRequestsSpec

set_option autoImplicit false
namespace Harness.Proofs.Headline
open JobChannel.HTTPS.Agent

def ControllerRequestsClosure : Prop :=
  PinnedSchedule → ProcessCore.ControllerEmissions → CoreRequestsAtCuts

theorem closeControllerRequests : ControllerRequestsClosure :=
  fun schedule emit => coreRequestsAtCuts (controllerAtCuts schedule emit)

theorem closeControllerRequestsFromLeaves
    (schedule : PinnedSchedule)
    (fresh : Kernel.Proofs.Direct.ProcessLaunch.FreshVisits)
    (coverage : ProcessCore.ControllerSites)
    (startup : ProcessCore.ControllerStartup)
    (transfers : ProcessCore.ControllerTransfers)
    (dispatch : ProcessCore.ControllerDispatch) : CoreRequestsAtCuts := by
  obtain ⟨forms, transport, sites⟩ := coverage
  apply closeControllerRequests schedule
  exact ProcessCore.assemble (forms := forms) fresh transport sites
    (fun visits trace elf tr supported => startup visits trace elf tr supported)
    (fun trace tr supported => transfers trace tr supported) dispatch

end Harness.Proofs.Headline
