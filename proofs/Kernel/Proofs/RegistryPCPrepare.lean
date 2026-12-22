import Kernel.Proofs.RegistryPCLoaderRule
import Kernel.Proofs.RegistryPCStack
import Kernel.Proofs.RoleLoaderPrepare
import Kernel.Proofs.LoaderBoundaryLaunch
import Kernel.Proofs.RegistryPCReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

registry_load RoleLoader.enter_roles
registry_load LoaderBoundary.launchCert
registry_load RoleLoader.start_image
registry_load RoleLoader.prepare_role

end Kernel.Proofs.Registry.PC
