import Kernel.Proofs.ProcessRunKillVictimQueue
import Kernel.Proofs.ProcessRunKillQueue
import Kernel.Proofs.AssemblyVisitLseek

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false

theorem killQueueAll : QueueRow (fun r _ _ _ => r = 26) Assembly.Slice.AnswerStop :=
  killQueueOf (killQueue fun hb => debugProtection hb) (victimQueue fun hb => debugProtection hb)

end Kernel.Proofs.Direct.SlotModel.ProcessKill
