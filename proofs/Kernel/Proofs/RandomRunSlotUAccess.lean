import Kernel.Proofs.RandomRunUAccess
import Kernel.Proofs.UserCopyRunSlotUAccess
import Kernel.Proofs.RandomRunSlotZero

namespace Kernel.Proofs.Direct.SlotModel.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.RandomRun (capped capped_bound permission fault deniedAnswer)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

slot_rule RandomRun.AtAccess.request
slot_rule RandomRun.AtCopy.request
slot_rule RandomRun.checkAccess
slot_rule RandomRun.accessDenied
slot_rule RandomRun.accessGranted

variable {i : Fin 16} {x y z : View}

end Kernel.Proofs.Direct.SlotModel.RandomRun
