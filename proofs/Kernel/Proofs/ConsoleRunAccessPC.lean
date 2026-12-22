import Kernel.Proofs.ConsoleRunPlanRule
import Kernel.Proofs.ConsoleRunAssemble

namespace Kernel.Proofs.Direct.Console.Framed
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

console_schedule poll
console_schedule emit
console_schedule Control.advance
console_schedule configure
console_schedule transmit

end Kernel.Proofs.Direct.Console.Framed
