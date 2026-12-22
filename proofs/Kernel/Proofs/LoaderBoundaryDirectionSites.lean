import Kernel.Proofs.LoaderBoundaryDirectionRule
import Kernel.Proofs.LoaderBoundaryValidate
import Kernel.Proofs.RoleLoaderHandoff
import Kernel.Proofs.RegistryPCStack

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_direction LoaderBoundary.launchCert
boundary_direction RoleLoader.prepare_role
boundary_direction RoleLoader.to_console

end Kernel.Proofs.Direct.LoaderBoundary.Direction
