import Kernel.Proofs.VisitDescriptorQueueJoin
import Kernel.Proofs.VisitDescriptorQueuePipe2
import Kernel.Proofs.VisitDupQueue
import Kernel.Proofs.VisitFcntlQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VisitDescriptor
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false

theorem descriptorsQueue :
    QueueRow (fun r _ _ _ => 27 ≤ r ∧ r ≤ 29) Assembly.Slice.AnswerStop :=
  descriptorsQueueOfRows RunGuardCold.Fresh.DescriptorQueue.pipe2Queue FsRun.Dup2.Reap.dup2Queue
    FcntlRow.fcntlQueue

end Kernel.Proofs.Direct.SlotModel.VisitDescriptor
