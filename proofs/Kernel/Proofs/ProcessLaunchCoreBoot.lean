import Kernel.Proofs.ProcessLaunchCoreVisit
import Kernel.Proofs.ProcessLaunchBoot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessLaunch
set_option autoImplicit false

theorem coreLaunchOfVisits (visits : FreshVisits) : CoreLaunch :=
  coreLaunch firstImages visits

end Kernel.Proofs.Direct.ProcessLaunch
