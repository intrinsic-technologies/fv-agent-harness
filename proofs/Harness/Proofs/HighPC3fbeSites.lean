import Harness.Proofs.HighPC3fbeHistory
import Harness.Proofs.HighPC3fbeQuoted

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3fbe

theorem sitesOfRules (d : Rules) : Sites := by
  intro r k t p _
  exact SiteRange.join (history d p) (quoted d p)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC3fbe
