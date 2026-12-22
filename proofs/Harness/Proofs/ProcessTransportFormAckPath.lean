import Harness.Proofs.ProcessTransportCursorScope
import Harness.Proofs.ProcessTransportFormAckSites
import Harness.Proofs.ProcessTransportFormHelpersSites

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

theorem ackSitesOfBlocks {r : KernelRun} {t : Nat}
    (body : AckSites r t) (helpers : ExecutesSite r t 0x9e4 ∧
      MoveForwardSites r t ∧ MoveBackSites r t ∧ NowNsSites r t ∧
      ClockSystemSites r t ∧ ClockResumeSites r t) :
    ∀ i, AckSite i → 0 < siteLength i → ExecutesSite r t i := by
  obtain ⟨call,move,ret,clock,enter,resume⟩ := helpers
  intro i hi _
  rcases hi with rfl | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · exact call
  · exact body.range i a b
  · exact move.range i a b
  · exact ret.range i a b
  · exact clock.range i a b
  · exact enter.range i a b
  · exact resume.range i a b

end JobChannel.HTTPS.Agent.ServiceElf.Transport
