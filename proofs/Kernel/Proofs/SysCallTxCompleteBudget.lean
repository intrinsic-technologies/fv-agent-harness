import Kernel.Proofs.SysCallTxCompletePoll
import Kernel.Proofs.NicAdminBudget

namespace Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.NicAdmin.Probe (Budget borrow count count_decreases)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {x : View}

theorem zf8 (af : Bool) (a : BitVec 8) : condHolds 4#4 (testSpec af a a) = (a == 0#8) := by
  have h : condHolds 4#4 (testSpec af a a) = (a &&& a == 0#8) := rfl
  rw [h,BitVec.and_self]

theorem byte1 : (byteRegGpr 1#3).toNat = 1 := by decide

end Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
