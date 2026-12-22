import Kernel.Proofs.NicExecPrologue
import Kernel.Proofs.NicAdminPollTest
import Kernel.Proofs.LoaderBoundaryDirectionRule

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_direction NicExec.guardedCall
boundary_direction NicExec.GuardCert.storeResult
boundary_direction NicExec.GuardCert.cmpRipZero
boundary_direction NicExec.prologue
boundary_direction NicAdmin.Probe.near

end Kernel.Proofs.Direct.LoaderBoundary.Direction
