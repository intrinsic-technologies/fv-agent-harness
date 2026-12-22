import Kernel.Proofs.UserCopyAdminReplay
import Kernel.Proofs.SysCallAdminXAqLow

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

recheck_admin_aq
  Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.AqTrackX
  Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.AqTick in
  Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.tailX
  Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.putIdT
  Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.putOpcodeT
  Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.loopStepT
  Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.pointT
  Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.copyT
  Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.ownerOffsetT
  Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.ownerStoreT
  Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.aqWriteT
  Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.aqPlanX
