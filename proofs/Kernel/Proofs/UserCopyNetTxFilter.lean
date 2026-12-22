import Kernel.Proofs.UserCopyNetTxReplay
import Kernel.Proofs.VisitTxFilter

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

copy_tx_cert
  Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx.step8
  Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx.readWord
  Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx.runHeader
  Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx.runTcp
  Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx.runBody
