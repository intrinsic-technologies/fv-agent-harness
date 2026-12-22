import Kernel.Proofs.NanoTimeSlotEntry
import Kernel.Proofs.NanoTimeSysUser
import Kernel.Proofs.UserMapRunSlotRegs
import Kernel.Proofs.NanoTimeSysBuffer

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

slot_rule NanoTime.Sys.ip206e1b
slot_rule NanoTime.Sys.store
slot_rule NanoTime.Sys.readEpoch
slot_rule NanoTime.Sys.storeEpoch
slot_rule NanoTime.Sys.realtime
slot_rule NanoTime.Sys.adjust
slot_rule NanoTime.Sys.call_copy
slot_rule NanoTime.Sys.restore
slot_rule NanoTime.Sys.AtCopy.finish

end Kernel.Proofs.Direct.SlotModel
