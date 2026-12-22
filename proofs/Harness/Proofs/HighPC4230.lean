import Harness.Proofs.HighPC4230Spec
import Harness.Proofs.HighPC4230Quote
import Harness.Proofs.HighPC4230Decode

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC4230

theorem sitesOfRules (g : Rules) : Sites := by
  intro r k t p _
  exact SiteRange.join (SiteRange.empty (a := 0x4230) (b := 0x4231) (by decide +kernel))
    (SiteRange.join (quoteRange g p) (decodeRange g p))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC4230
