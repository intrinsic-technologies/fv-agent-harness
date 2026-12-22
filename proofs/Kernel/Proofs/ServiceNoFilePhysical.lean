import Kernel.Proofs.ServiceNoFileSpec
import Kernel.Proofs.ServiceNoFileFrame
import Kernel.Proofs.ProcessBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ServiceNoFile
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem atUser : AtUser := by
  intro w e sig b j boot cov p small other user
  have safe := (ProcessBoundary.visit boot cov user).2.user.system.fixed.service
  rw [(ProcessBoundary.replay (sig := sig) boot).state cov]
  exact Safe.excludes safe p small other

end Kernel.Proofs.Direct.ServiceNoFile
