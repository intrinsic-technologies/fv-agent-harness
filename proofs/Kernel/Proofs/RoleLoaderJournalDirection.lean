import Kernel.Proofs.RoleLoaderJournalFx
import Kernel.Proofs.LoaderBoundaryDirectionReport

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader.Journal
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_direction RoleLoader.Journal.memcpy
boundary_direction RoleLoader.Journal.clear_record
boundary_direction RoleLoader.Journal.put_runnable
boundary_direction RoleLoader.Journal.put_id
boundary_direction RoleLoader.Journal.put_permissions
boundary_direction RoleLoader.Journal.init_finish

end Kernel.Proofs.Direct.RoleLoader.Journal
