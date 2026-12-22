import Kernel.Proofs.DwordCompareRegs
import Kernel.Proofs.SlotModelForms

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

slot_rule PrepCert.Form.cmp32X_bus
slot_rule PrepMap.cmpReg32_ok
slot_rule DwordCompare.ip20144b
slot_rule DwordCompare.ip2018e2

end Kernel.Proofs.Direct.SlotModel
