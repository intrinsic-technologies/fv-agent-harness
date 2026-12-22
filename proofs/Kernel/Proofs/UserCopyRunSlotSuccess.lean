import Kernel.Proofs.UserCopyRunSlotTransfer
import Kernel.Proofs.UserMapRunSlotVa

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

slot_rule UserCopy.Bulk.translate
slot_rule UserCopy.Bulk.prepare
slot_rule UserCopy.Bulk.cycle
slot_rule UserCopy.Bulk.Progress.run
slot_rule UserCopy.Bulk.loop
slot_rule UserCopy.Bulk.success

end Kernel.Proofs.Direct.SlotModel
