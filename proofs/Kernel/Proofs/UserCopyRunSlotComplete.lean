import Kernel.Proofs.UserCopyRunComplete
import Kernel.Proofs.UserCopyRunSlotSuccess
import Kernel.Proofs.UserCopyRunSlotStr

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

slot_rule UserCopy.Bulk.copy

end Kernel.Proofs.Direct.SlotModel
