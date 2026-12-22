import Kernel.Proofs.SlotModel
import Kernel.Proofs.UserMapRunMul32
import Kernel.Proofs.UserMapRunCmp
import Kernel.Proofs.UserMapRunMasks

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

slot_rule UserMap.sub64_ok
slot_rule UserMap.sar64_ok
slot_rule UserMap.imul64_ok
slot_rule UserMap.imul32Imm32_ok
slot_rule UserMap.and64_ok
slot_rule UserMap.test32Imm32_ok
slot_rule UserMap.cmpMem32Reg_ok
slot_rule UserMap.ip20541e
slot_rule UserMap.ip20568f
slot_rule UserMap.ip2056c0
slot_rule UserMap.ip207c0a
slot_rule UserMap.ip207cbd
slot_rule UserMap.ip207ccf

end Kernel.Proofs.Direct.SlotModel
