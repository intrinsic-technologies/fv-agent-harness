import Harness.Spec.Headline.Conversation
import Harness.Spec.Headline.Wire
import Harness.Proofs.Guarantees.SegmentService
import Harness.Proofs.Guarantees.SegmentWire
import Harness.Proofs.Guarantees.AuthorizePhysical
import Harness.Proofs.Guarantees.ClosureController
import Harness.Proofs.Guarantees.ClosureWireView
import Harness.Proofs.AppWalkRouteFacts
import Harness.Proofs.ProcessTransportBufferGuestUdec
import Harness.Proofs.ProcessTransportPollTail

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Harness.Proofs.Selected

open Kernel.Spec.Execution
open JobChannel.Controller (Edition)
open JobChannel.HTTPS.Agent
open Harness.Spec.Headline

theorem pinnedEgressGuarantee : Harness.Spec.Headline.EgressGuarantee :=
  open Harness.Proofs.Headline in
  open JobChannel.HTTPS.Agent.ServiceElf.Transport in
  open JobChannel.HTTPS.Agent.ServiceElf.History.Machine (certProtectedDeliver) in
  open JobChannel.HTTPS.Agent.ServiceElf.Buffer.Certified (bufferGuest) in by
  unfold Harness.Spec.Headline.EgressGuarantee
  obtain ⟨views,calls,seen,http⟩ := serviceAtSegments
  obtain ⟨writes,offline⟩ := physicalAuthorizationOfView views calls http
  have route : ServiceRoute := AppWalk.routeAtCuts seen Poll.tailReplay (segmentOfflineCalls seen)
    (segmentOnlineCalls seen) bufferGuest certProtectedDeliver.highDeliver
  have wire := closeWireTransportAtBootOfView views route
  constructor
  · intro r ed run t cov
    exact ⟨framesFromService cov,writes r ed run t cov,
      fun absent => (offline r ed run t cov absent).2.1,
      closeRequestsFromControllerExecution r ed run t cov,wire r ed run t cov⟩
  · intro ρ coins left right ed ed' t valid
    exact closeWirePrivacy wire coins left right ed ed' t valid

end Harness.Proofs.Selected
