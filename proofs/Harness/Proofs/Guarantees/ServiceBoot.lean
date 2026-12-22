import Harness.Proofs.Guarantees.TokenReturn
import Harness.Proofs.Guarantees.ClosureLaunch
import Harness.Proofs.Guarantees.ClosurePipeHistory
import Harness.Proofs.Guarantees.ClosureWirePhysical
import Harness.Proofs.Guarantees.ScheduledCoreProof
import Harness.Proofs.Guarantees.ProcessServiceCallsFacts
import Harness.Proofs.ProcessHighDeliverProtectedClosed
import Harness.Proofs.ProcessServiceCallsResume
import Harness.Proofs.ProcessServiceCallsPrior
import Kernel.Proofs.ProcessPipeCallJournalBoot
import Kernel.Proofs.ProcessSwitchScalarReturn

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Harness.Proofs.Headline
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.HTTPS.Agent.ServiceElf.History.Machine (certProtectedDeliver)
open _root_.Kernel.Proofs.Direct

theorem servicePriorAtBoot : ServiceTrace.ViewFromPrior := by
  obtain ⟨images, _, visits, _⟩ := closeLaunchAtBoot
  have sched : PinnedSchedule :=
    pinnedSchedule (@visits) (@ProcessPipeCall.receipts _)
      (ProcessSwitch.ImageCuts.scalarReturns images) bootPipeHistory.1
  exact @ServiceTrace.viewFromImages sched images
    (ServiceTrace.TokenReads.resume ServiceTrace.tokenReadsAtBoot)

theorem serviceAtBoot (post : ServiceTrace.Post) :
    ServiceTrace.ViewAtTlsCut ∧ ServiceCalls ∧ ProcessScrub.Observed := by
  have seen : ProcessScrub.Observed :=
    ServiceTrace.observedOfPostPrior servicePriorAtBoot physicalServiceForms post
      certProtectedDeliver ServiceTrace.tokenReturnAtBoot
  exact ⟨ServiceTrace.viewAfterObserved servicePriorAtBoot seen,
    ServiceTrace.serviceCalls seen, seen⟩

end Harness.Proofs.Headline
