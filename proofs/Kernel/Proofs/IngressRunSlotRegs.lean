import Kernel.Proofs.BorrowFormsCopy
import Kernel.Proofs.BorrowFormsValidate
import Kernel.Proofs.SlotModelForms

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace SlotModel
slot_rule PrepCert.Form.add32Imm8X_bus
slot_rule PrepMap.cmpReg32X_ok
slot_rule PrepMap.lea32X_ok
slot_rule PrepMap.sub32_ok
slot_rule PrepMap.sub32X_ok
slot_rule Borrow.and32X_ok
slot_rule Borrow.sub32Imm8_ok

end SlotModel

end Kernel.Proofs.Direct
