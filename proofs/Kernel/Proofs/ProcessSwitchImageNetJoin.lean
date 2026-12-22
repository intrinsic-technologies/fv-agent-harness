import Kernel.Proofs.ProcessSwitchImageNetCases
import Kernel.Proofs.BlockedOriginGroups
import Kernel.Proofs.ProcessSwitchSimpleBound
import Kernel.Proofs.BlockedOriginOrdinary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
set_option autoImplicit false
set_option maxRecDepth 8192

theorem netOther : NetOther := by
  apply netOtherOf
  intro w e sig b j i n ip d entry call refusal lt bound
  exact refusedBound PipeRetry.beforeBound PipeRetry.ordinaryKeeps entry call refusal lt bound

end Kernel.Proofs.Direct.ProcessSwitch
