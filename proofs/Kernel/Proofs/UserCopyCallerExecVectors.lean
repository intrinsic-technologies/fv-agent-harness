import Kernel.Proofs.UserCopyCallerExecIn
import Kernel.Proofs.UserCopyExecSegment
import Kernel.Proofs.UserCopyFsRule
import Kernel.Proofs.AssemblyExecInputSource

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

fs_handler [
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.followStable =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.followStableU,
  Kernel.Proofs.Direct.SlotModel.HighCert.segStageS =>
    Kernel.Proofs.Direct.SlotModel.HighCert.segStageU,
  Kernel.Proofs.Direct.SlotModel.HighCert.sourceStageS =>
    Kernel.Proofs.Direct.SlotModel.HighCert.sourceStageU,
  Kernel.Proofs.Direct.SlotModel.HighCert.execPtrPlanS =>
    Kernel.Proofs.Direct.SlotModel.HighCert.execPtrPlanU,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.strPlanS =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.strPlanU
] in
  Kernel.Proofs.Direct.SlotModel.HighCert.ptrStageOfS
  Kernel.Proofs.Direct.SlotModel.HighCert.strStageOfS
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.vectorBridgeS
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.toValidateS
