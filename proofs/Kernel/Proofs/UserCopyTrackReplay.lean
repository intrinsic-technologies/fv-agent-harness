import Kernel.Proofs.UserCopyTrackReplayCore
import Kernel.Proofs.NicAdminMacCopySEntry

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
copyu_read SlotModel.StackCopy.UserCopy.Bulk.copyOutX
copyu_read SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyOutX
end Kernel.Proofs.Direct.SlotModel.StackCopy
