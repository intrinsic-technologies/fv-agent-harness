import Harness.Proofs.Guarantees.SegmentOffline
import Harness.Proofs.Guarantees.SegmentOnline
import Harness.Proofs.Guarantees.SegmentPost

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.SegmentTLS

theorem servicePost : ServiceTrace.Post :=
  post online offline

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SegmentTLS
