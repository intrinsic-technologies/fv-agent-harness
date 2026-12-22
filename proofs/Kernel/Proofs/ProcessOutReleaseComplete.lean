import Kernel.Proofs.ProcessOutReleaseRows
import Kernel.Proofs.ProcessOutReleaseLiveRows
import Kernel.Proofs.ProcessOutRemoveZero
import Kernel.Proofs.ProcessOutsideSelected

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
set_option autoImplicit false

theorem Release.surviving : Release.LiveRow := Release.liveRow route inodePutIntact

theorem Release.survivingPeers : Release.PeerRow := Release.peerRow route inodePutIntact

end Kernel.Proofs.Direct.ProcessOutside
