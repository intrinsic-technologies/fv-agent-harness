import Kernel.Proofs.ColdGuardPaging
import Kernel.Proofs.ColdGuardRng
import Kernel.Proofs.RegistryPCRule

namespace Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

registry_pc ColdGuard.Rng.boot_certificate
registry_pc ColdGuard.Clock.entry
registry_pc ColdGuard.Clock.exit
registry_pc ColdGuard.Paging.run

end Kernel.Proofs.Registry.PC
