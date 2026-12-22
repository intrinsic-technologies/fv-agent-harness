import Harness.Spec.Headline.Conversation
import Harness.Spec.Headline.Provider
import Harness.Spec.Tools.Observable
import Harness.Proofs.Guarantees.SegmentService
import Harness.Proofs.Guarantees.ToolsComplete
import Harness.Proofs.Guarantees.ClosureControllerIngress
import Harness.Proofs.Guarantees.ClosureFilesComplete
import Harness.Proofs.Guarantees.ReplyHistoryService

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Harness.Proofs.Selected

open Kernel.Spec.Execution
open JobChannel.Controller (Edition)
open JobChannel.HTTPS (ProviderLog)
open JobChannel.HTTPS.Agent
open Harness.Spec.Headline

theorem pinnedIngressGuarantee : Harness.Spec.Headline.IngressGuarantee :=
  open Harness.Proofs in
  open Harness.Proofs.Headline in
  open JobChannel.HTTPS.Agent.ServiceElf.Transport in by
  unfold Harness.Spec.Headline.IngressGuarantee
  obtain ⟨views,calls,_,http⟩ := serviceAtSegments
  have trace := ReplyHistory.physicalHistoriesOfView views calls http
  obtain ⟨accepted,workspace⟩ := toolsComplete
  obtain ⟨children,outside⟩ := closeFilesComplete.2
  intro r ed run t cov
  refine ⟨rejectedFramesIsolated cov,?_,accepted r ed run t cov,
    workspace r ed run t cov,children r ed run t cov,outside r ed run t cov⟩
  intro server tls auth
  exact ⟨closeCommandOrderingWithController trace.ordered r ed run t cov server tls auth,
    closeProviderSilenceWithController trace.ordered r ed run t cov server tls auth⟩

end Harness.Proofs.Selected
