import Kernel.Proofs.ProcessSwitchForkBound
import Kernel.Proofs.ProcessSwitchSimpleBound
import Kernel.Proofs.ProcessSwitchExitBound
import Kernel.Proofs.ProcessSwitchKillBound
import Kernel.Proofs.ProcessSwitchFaultBound

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open PipeRetry (OtherCalls beforeBound ordinaryKeeps)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 370000

theorem otherCalls : OtherCalls (fun n => n = 22 ∨ n = 25 ∨ n = 26 ∨ n = 31 ∨ 37 ≤ n) := by
  intro w e sig b j i n ip d entry call num lt inside limit
  rcases num with fork | exit | kill | getpid | refused
  · exact forkBound entry call fork lt inside limit
  · exact exitBound entry call exit lt inside limit
  · exact SlotModel.ProcessKill.killBound entry call kill lt inside limit
  · exact getpidBound beforeBound ordinaryKeeps entry call getpid lt inside limit
  exact refusedBound beforeBound ordinaryKeeps entry call (.inl refused) lt limit

end Kernel.Proofs.Direct.ProcessSwitch
