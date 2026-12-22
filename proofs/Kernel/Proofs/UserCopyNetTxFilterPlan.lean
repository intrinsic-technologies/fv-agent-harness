import Kernel.Proofs.UserCopyNetTxBase
import Kernel.Proofs.UserCopyNetReplay
import Kernel.Proofs.UserCopyNetTxVisit
import Kernel.Proofs.UserCopyNetTxMac
import Kernel.Proofs.UserCopyNetTxFilter
import Kernel.Proofs.VisitTxSendChoices
import Kernel.Proofs.VisitTxSendCleanFilter

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

copy_tx_cert Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.packetReads

copy_net_replay Kernel.Proofs.CopyNetTx [
  Kernel.Proofs.Direct.SlotModel.StackOnly.RxRoute.Cert =>
    Kernel.Proofs.Direct.SlotModel.StackOnly.CopyRoute.Cert,
  Kernel.Proofs.Direct.SlotModel.StackOnly.RxRoute.HighCert.Checked =>
    Kernel.Proofs.Direct.SlotModel.StackOnly.CopyRoute.HighCert.Checked,
  Kernel.Proofs.Direct.SlotModel.StackOnly.RxRoute.HighCert.Checked.ofDirect =>
    Kernel.Proofs.Direct.SlotModel.StackOnly.CopyRoute.HighCert.Checked.ofDirect,
  Kernel.Proofs.Direct.SlotModel.StackOnly.RxRoute.HighCert.Checked.weaken =>
    Kernel.Proofs.Direct.SlotModel.StackOnly.CopyRoute.HighCert.Checked.weaken,
  Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert.skipBooked =>
    Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert.skipBookedCopy,
  Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert.txVisitBooked =>
    Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert.txVisitBookedCopy
] in
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.filterBody
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.filterStart
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.copy
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.filterRun
