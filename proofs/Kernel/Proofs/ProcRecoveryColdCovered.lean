import Kernel.Proofs.ProcRecoveryColdPaths
import Kernel.Proofs.ProcRecoveryLoadByte

namespace Kernel.Proofs.Direct.ProcRecovery.Cold
open LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

elf_guard Validate.restoreCovered
boundary_direction ProcRecovery.Cold.Validate.restoreCovered

end Kernel.Proofs.Direct.ProcRecovery.Cold
