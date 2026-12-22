import Harness.Proofs.ProcessTransportSendSites
import Harness.Proofs.HelperSites

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

theorem sendCallSitesOfHelpers (helpers : Syscall2Helpers) : SendCallSites := by
  intro r k t i p view lo hi sys
  obtain ⟨enter,resume⟩ := helpers p view
  by_cases before : i < 0xef3
  · exact enter i lo before
  have gap : SiteRange r t 0xef4 0xef5 := SiteRange.empty (by decide +kernel)
  exact (gap.join resume) i (by omega) hi

end JobChannel.HTTPS.Agent.ServiceElf.Transport
