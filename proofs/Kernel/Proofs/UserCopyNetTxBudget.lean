import Kernel.Proofs.UserCopyNetTxReplay
import Kernel.Proofs.VisitTxSendTests

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

copy_tx_cert
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Budget.budget_check
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Budget.verdict
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Budget.enter
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Budget.leave
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Budget.inc_frame
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Budget.add_bytes
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Budget.success
