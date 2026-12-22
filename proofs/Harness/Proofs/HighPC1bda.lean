import Harness.Proofs.HighPC1bdaHeader
import Harness.Proofs.HighPC1bdaName
import Harness.Proofs.HighPC1bdaMatch

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC1bda

theorem sitesOfRules (rules : Rules) : Sites := by
  intro r k t p view
  exact SiteRange.join (headerRange rules p)
    (SiteRange.join (nameRange rules p) (matchRange rules p))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC1bda
