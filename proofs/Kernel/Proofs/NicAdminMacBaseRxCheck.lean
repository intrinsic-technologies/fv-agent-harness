import Kernel.Proofs.NicAdminMacCopyRxCheck
import Kernel.Proofs.SlotStackEntry
import Kernel.Proofs.SlotStackLoop

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
tamex_read SlotModel.StackCopy.SCert.bind
tamex_read SlotModel.StackCopy.SCert.weaken
tamex_read SlotModel.StackCopy.SCert.atPc
tamex_read SlotModel.StackCopy.UserMap.translate_leaf
end Kernel.Proofs.Direct.SlotModel.StackCopy
