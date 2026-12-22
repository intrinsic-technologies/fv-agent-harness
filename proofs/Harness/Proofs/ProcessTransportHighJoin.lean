import Harness.Proofs.ProcessTransportHighSites
import Harness.Proofs.HighPC18e5Spec
import Harness.Proofs.HighPC1bdaSpec
import Harness.Proofs.HighPC1e70Spec
import Harness.Proofs.HighPC2100Spec
import Harness.Proofs.HighPC239dSpec
import Harness.Proofs.HighPC2670Spec
import Harness.Proofs.HighPC2920Spec
import Harness.Proofs.HighPC2bcaSpec
import Harness.Proofs.HighPC2e00Spec
import Harness.Proofs.HighPC3040Spec
import Harness.Proofs.HighPC3350Spec
import Harness.Proofs.HighPC3660Spec
import Harness.Proofs.HighPC3970Spec
import Harness.Proofs.HighPC3c80Spec
import Harness.Proofs.HighPC3fbeSpec
import Harness.Proofs.HighPC4230Spec
import Harness.Proofs.HighPC4490Spec
import Harness.Proofs.HighPC4710Spec
import Harness.Proofs.HighPC4991Spec

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

theorem highSitesOfRanges
    (h18e5 : HighPC18e5.Sites)
    (h1bda : HighPC1bda.Sites)
    (h1e70 : HighPC1e70.Sites)
    (h2100 : HighPC2100.Sites)
    (h239d : HighPC239d.Sites)
    (h2670 : HighPC2670.Sites)
    (h2920 : HighPC2920.Sites)
    (h2bca : HighPC2bca.Sites)
    (h2e00 : HighPC2e00.Sites)
    (h3040 : HighPC3040.Sites)
    (h3350 : HighPC3350.Sites)
    (h3660 : HighPC3660.Sites)
    (h3970 : HighPC3970.Sites)
    (h3c80 : HighPC3c80.Sites)
    (h3fbe : HighPC3fbe.Sites)
    (h4230 : HighPC4230.Sites)
    (h4490 : HighPC4490.Sites)
    (h4710 : HighPC4710.Sites)
    (h4991 : HighPC4991.Sites) : HighSites := by
  intro r k t p view
  exact SiteRange.join
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (h18e5 p view)
          (h1bda p view))
        (SiteRange.join
          (h1e70 p view)
          (h2100 p view)))
      (SiteRange.join
        (SiteRange.join
          (h239d p view)
          (h2670 p view))
        (SiteRange.join
          (h2920 p view)
          (SiteRange.join
            (h2bca p view)
            (h2e00 p view)))))
    (SiteRange.join
      (SiteRange.join
        (SiteRange.join
          (h3040 p view)
          (h3350 p view))
        (SiteRange.join
          (h3660 p view)
          (SiteRange.join
            (h3970 p view)
            (h3c80 p view))))
      (SiteRange.join
        (SiteRange.join
          (h3fbe p view)
          (h4230 p view))
        (SiteRange.join
          (h4490 p view)
          (SiteRange.join
            (h4710 p view)
            (h4991 p view)))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
