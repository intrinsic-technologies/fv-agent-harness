import Kernel.Proofs.UserCopyNetTxReplay
import Kernel.Proofs.VisitTxSendAddress

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

copy_tx_cert
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Mac.header
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Mac.Header.reject
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Mac.runAddresses
