import Kernel.Proofs.UserCopyNetTxBase
import Kernel.Proofs.UserCopyNetTxIssue
import Kernel.Proofs.UserCopyNetTxBudget
import Kernel.Proofs.VisitTxSendDecision
import Kernel.Proofs.VisitTxSendCleanReturn
import Kernel.Proofs.VisitTxSendCleanReply

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

copy_net_replay Kernel.Proofs.CopyNetTx [
  Kernel.Proofs.Direct.SlotModel.StackOnly.RxRoute.Cert =>
    Kernel.Proofs.Direct.SlotModel.StackOnly.CopyRoute.Cert,
  Kernel.Proofs.Direct.SlotModel.StackOnly.RxRoute.HighCert.txEarly =>
    Kernel.Proofs.Direct.SlotModel.StackOnly.CopyRoute.HighCert.txEarly,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.stackLeaf =>
    Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.stackLeafCopy,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Budget.leaf =>
    Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Budget.leafCopy,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Budget.Cursor.mark =>
    Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Budget.Cursor.markCopy
] in
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Budget.Cursor.decision
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.early
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.denied
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.reply
