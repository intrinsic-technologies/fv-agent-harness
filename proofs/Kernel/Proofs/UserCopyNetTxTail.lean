import Kernel.Proofs.UserCopyNetTxReplay
import Kernel.Proofs.VisitTxSendTail

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

copy_tx_cert
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Descriptor.budgetBranch
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Descriptor.granted
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Descriptor.select
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Descriptor.control
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Descriptor.advance
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Descriptor.bellArgs
