import Kernel.Proofs.UserCopyNetReplay
import Kernel.Proofs.VisitTxSendCleanBase

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

copy_net_replay Kernel.Proofs.CopyNetTx [] in
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.Plan
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.Plan.after
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.Plan.weaken
