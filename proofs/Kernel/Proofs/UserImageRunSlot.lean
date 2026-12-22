import Kernel.Proofs.UserImageRunSlotCount
import Kernel.Proofs.UserImageRunSlotLeaves

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule UserImage.Caller.run

end Kernel.Proofs.Direct.SlotModel
