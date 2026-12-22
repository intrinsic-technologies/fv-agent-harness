import Kernel.Proofs.ProcessOutExecCuts
import Kernel.Proofs.ProcessOutExecBridge
import Kernel.Proofs.ProcessOutExecContext
import Kernel.Proofs.ProcessOutExecCleanupPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Exec
set_option autoImplicit false
set_option maxRecDepth 8192

theorem row (front : Front) (fresh : Fresh) (sweep : Release.ExecSweep)
    (exit : Release.ExitRelease) (put : InodePut) : ExecRow :=
  rowOf front sweep put (loadOf loadBefore) (contextOf contextBefore fresh)
    (ofExitRelease exit put) (cleanupOf cleanupBefore)

end Kernel.Proofs.Direct.ProcessOutside.Exec
