import Harness.Proofs.Guarantees.ServiceBoot
import Harness.Proofs.Guarantees.SegmentComplete
import Harness.Proofs.Guarantees.HttpPage

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace Harness.Proofs.Headline
open JobChannel.HTTPS.Agent.ServiceElf.Transport

theorem serviceAtSegments :
    ServiceTrace.ViewAtTlsCut ∧ ServiceCalls ∧ ProcessScrub.Observed ∧
    ServiceObservable.OnlineHistory.PhysicalRun := by
  obtain ⟨views,calls,seen⟩ := serviceAtBoot SegmentTLS.servicePost
  exact ⟨views,calls,seen,ServiceObservable.HttpRoute.blackBoxHttp seen⟩

end Harness.Proofs.Headline
