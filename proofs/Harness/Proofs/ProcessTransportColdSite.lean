import Harness.Proofs.ProcessSlotMiscSpec
import Harness.Proofs.ProcessTransportColdSiteSpec
import Harness.Proofs.ProcessTransportCursorSiteResult
import Harness.Proofs.ServiceElfOpsMain

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open JobChannel.Startup
open _root_.Harness.Proofs.ProcessSlotTransport (CldStep)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem coldSiteOfCld (cld : CldStep) : ColdSite := by
  intro r k t horizon _ j s u bytes site
  have pin : Slice image 0 [0xfc] :=
    Ops.pinned0 (σ := Slot.Mem) (by decide)
  obtain rfl := site.bytes pin
  have before := site.before
  have out := cld (j := j) (sig := r.signals) (s := s) (t := u)
    (bootPin r) (horizon.cov.mono site.lt) before.user site.user site.event
    before.clear before.mapped site.ready before.agree site.code site.step
  exact SiteOutput.ofAfter out (by rw [site.ip]; exact fun _ h => h)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
