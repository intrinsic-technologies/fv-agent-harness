import Kernel.Proofs.UserCopyNetTxDecision
import Kernel.Proofs.UserCopyNetTxFilterPlan
import Kernel.Proofs.UserCopyNetTxRing
import Kernel.Proofs.UserCopyNetTxPoll
import Kernel.Proofs.VisitTxSendCleanJoin

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

copy_net_replay Kernel.Proofs.CopyNetTx [] in
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.charge
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.finish
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.send
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.body
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.handlerPlan
