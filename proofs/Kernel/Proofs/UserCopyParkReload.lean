import Kernel.Proofs.UserCopyParkChoose
import Kernel.Proofs.UserCopyRankQueue
import Kernel.Proofs.UserCopyFaultLoad

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
set_option autoImplicit false

theorem reloads : QueueReloads where
  landing := fun p cut svc inputs queue => landingRankedQueue p cut svc inputs queue
  fault := fun h cut svc inputs allowed ctx loc word run queue =>
    faultLoadQueue h cut svc inputs allowed ctx loc word run queue

end Kernel.Proofs.Direct.CopyGuard
