import Kernel.Proofs.HighCopyStackCycle
import Kernel.Proofs.HighCopyStackBuffers
import Kernel.Proofs.UserCopyRunSlotComplete

namespace Kernel.Proofs.Direct.SlotModel.StackOnly
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

highcopy_stack_rule UserCopy.Bulk.Piece.transfer
highcopy_stack_rule UserCopy.Bulk.Request.space
highcopy_stack_rule UserCopy.Bulk.Progress.head
highcopy_stack_rule UserCopy.Bulk.Progress.done
highcopy_stack_rule UserCopy.Bulk.Progress.run
highcopy_stack_rule UserCopy.Bulk.loop
highcopy_stack_rule UserCopy.Bulk.success
highcopy_stack_rule UserCopy.Bulk.copy

end Kernel.Proofs.Direct.SlotModel.StackOnly
