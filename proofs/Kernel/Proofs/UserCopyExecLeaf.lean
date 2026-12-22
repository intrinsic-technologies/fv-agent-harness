import Kernel.Proofs.UserCopyFsRule
import Kernel.Proofs.FamilyExecCommitBranch

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

fs_handler [] in
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecKernelVisit.leafPlan
