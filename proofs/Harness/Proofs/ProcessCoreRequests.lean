import Harness.Proofs.ProcessCoreRequestsSpec
import Harness.Proofs.ProcessCoreJournal
import Harness.Proofs.Guarantees.ScheduledCore
import Harness.Proofs.Headline.Core
import Harness.Proofs.ProcessCut

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.Headline
open Harness.Spec.Headline JobChannel.HTTPS.Agent

theorem controllerAtCuts (schedule : PinnedSchedule)
    (emit : ProcessCore.ControllerEmissions) : ControllerAtCuts := by
  intro r ed run t cov
  obtain ⟨_,first | ⟨early,_⟩⟩ := ProcessCut.start r t
  · have trace := schedule r ed run _ _ first (ProcessCut.covered cov)
    exact .inr ⟨(trace.view.checked trace.kernel trace.first).frames,
      emit trace.kernel trace.first trace.covered trace.view run.2.2⟩
  · exact .inl early.symm

theorem coreRequestsAtCuts (ctrl : ControllerAtCuts) : CoreRequestsAtCuts := by
  intro r ed run t cov
  rcases ctrl r ed run t cov with empty | ⟨frames,emits⟩
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_eq empty)]
    exact coreRequests_zero _ _ _
  · exact coreRequests frames emits

end Harness.Proofs.Headline
