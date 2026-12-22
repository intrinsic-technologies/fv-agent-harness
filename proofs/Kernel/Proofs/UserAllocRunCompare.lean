import Kernel.Proofs.SlotModel
import Kernel.Proofs.MemCmpFamilyWide

namespace Kernel.Proofs.Direct.SlotModel
open scoped Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

slot_rule Form.MemCmpRun.bus
slot_rule Form.MemCmpRun.verified
slot_rule Form.cmpMem64Reg_ok
end Kernel.Proofs.Direct.SlotModel
