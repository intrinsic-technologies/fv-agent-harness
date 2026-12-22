import Kernel.Proofs.FamilyExecPreSource
import Kernel.Proofs.FamilyExecPreValidate
import Kernel.Proofs.FamilyExecPreRefuseKeep
import Kernel.Proofs.ProcessRunDriverReplay
import Kernel.Proofs.AssemblyDriverFramedRule

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.TailChecked sourceCall
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.TailChecked validateOk
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.TailChecked validateFailK
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.TailChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.TailFramed sourceCall
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.TailChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.TailFramed validateOk
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.TailChecked
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.TailFramed validateFailK
