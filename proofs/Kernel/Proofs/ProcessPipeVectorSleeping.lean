import Kernel.Proofs.ProcessPipeVectorCallback
import Kernel.Proofs.ProcessPipeVectorCarry
import Kernel.Proofs.ProcessPipeVectorPlans
import Kernel.Proofs.PipeRetryReach
import Kernel.Proofs.ProcessLaunch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVector
set_option autoImplicit false
set_option maxRecDepth 8192

theorem sleepingHistoryKernel (call : PipeRetry.SleepingVector) : HistoryWithKernel PipeRetry.Sleepers :=
  historyWithKernel (framedWithKernel PipeRetry.Sleepers vectorPlans call
    ProcessBoundary.replay ProcessLaunch.topology)

end Kernel.Proofs.Direct.ProcessPipeVector
