import Kernel.Proofs.FamilyExecValidateScanCore

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Validate.restoreSuccessGen

tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Validate.finishFrom

end Kernel.Proofs.Direct.SlotModel.StackCopy
