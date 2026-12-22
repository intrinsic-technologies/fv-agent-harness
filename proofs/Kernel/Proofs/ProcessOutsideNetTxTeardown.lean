import Kernel.Proofs.ProcessOutsideNetTxAdmin
import Kernel.Proofs.ProcessOutsideNetTxStop

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

outside_cost Kernel.Proofs.OutsideNet [
  Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.adminRunSplitPollNextCertified =>
    Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.Outside.withNext,
  Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.adminRunSplitPollKeptCertified =>
    Kernel.Proofs.Direct.SlotModel.NetRun.Admin.X.Low.Outside.withKept
] in Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.sqRunNext
     Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.cqBranch
     Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown.plan
