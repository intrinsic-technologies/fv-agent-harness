import Kernel.Proofs.FamilyWait4Join
import Kernel.Proofs.FamilyWait4Slot

namespace Kernel.Proofs.Direct.SlotModel
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

slot_rule FamilyWait4.toReturn
slot_rule FamilyWait4.bodyNone
slot_rule FamilyWait4.bodyZombie
slot_rule FamilyWait4.quietFree
slot_rule FamilyWait4.afterFree
slot_rule FamilyWait4.afterOk
slot_rule FamilyWait4.afterFail

stack_read FamilyWait4.toReturn
stack_read FamilyWait4.bodyNone
stack_read FamilyWait4.bodyZombie
stack_read FamilyWait4.quietFree
stack_read FamilyWait4.afterFree
stack_read FamilyWait4.afterOk
stack_read FamilyWait4.afterFail

end Kernel.Proofs.Direct.SlotModel
