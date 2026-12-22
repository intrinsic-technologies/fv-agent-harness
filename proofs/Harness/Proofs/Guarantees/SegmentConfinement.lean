import Harness.Spec.Headline.Conversation
import Harness.Spec.Headline.Provider
import Harness.Proofs.Guarantees.SegmentService
import Harness.Proofs.Guarantees.SegmentScrub
import Harness.Proofs.Guarantees.ClosureFilesComplete
import Harness.Proofs.Guarantees.TokenAccess
import Harness.Proofs.Guarantees.ReplyHistoryService
import Harness.Proofs.Guarantees.Stores
import Harness.Proofs.ProcessServiceCompare
import Kernel.Proofs.TokenReplay

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Harness.Proofs.Selected

open Kernel.Spec.Execution
open JobChannel.Controller (Edition)
open JobChannel.HTTPS.Agent
open Harness.Spec.Headline

theorem pinnedConfinementGuarantee : Harness.Spec.Headline.ConfinementGuarantee :=
  open Harness.Proofs in
  open Harness.Proofs.Headline in
  open JobChannel.HTTPS.Agent.ServiceElf.Transport in by
  unfold Harness.Spec.Headline.ConfinementGuarantee
  obtain ⟨views,calls,seen,http⟩ := serviceAtSegments
  have trace := ReplyHistory.physicalHistoriesOfView views calls http
  have scrub := ProcessScrub.scrubAtSegmentCuts views seen
  refine ⟨?_,ProcessServiceCompare.ofHistories trace⟩
  intro r ed run t cov
  obtain ⟨roles,reads,isolated⟩ := closeFilesComplete.1 r ed run t cov
  exact ⟨roles,reads,isolated,tokenAccess pinned (fun _ c => (closeFilesComplete.1 r ed run _ c).2.2) cov,
    Kernel.Proofs.CoveredRun.tokenFileIsolated
      (d := Harness.Spec.Deployment.destination) (r := r.toKernelRun) (t := t) cov,
    writesConfined cov,kernelSafeAt cov,scrub r ed run t cov⟩

end Harness.Proofs.Selected
