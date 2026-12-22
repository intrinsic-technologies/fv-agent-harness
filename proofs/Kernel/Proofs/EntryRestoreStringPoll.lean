import Kernel.Proofs.EntryRestoreNicWaitExit
import Kernel.Proofs.LoaderBoundaryDirectionRule

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_direction EntryRestore.Nic.Wait.success
boundary_direction EntryRestore.Nic.Wait.failure

end Kernel.Proofs.Direct.LoaderBoundary.Direction
