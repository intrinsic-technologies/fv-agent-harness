import Harness.Proofs.HighPC3040Entry
import Harness.Proofs.HighPC3040Member
import Harness.Proofs.HighPC3040Colon

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3040

theorem sitesOfRules (rules : Rules) : Sites := by
  intro r k t p _
  exact SiteRange.join (entryRange p rules)
    (SiteRange.join (memberRange p rules) (colonRange p rules))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3040
