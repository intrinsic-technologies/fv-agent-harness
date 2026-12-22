import Kernel.Proofs.UserCopyNetRxVisit
import Kernel.Proofs.UserCopyNetRxFront

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

copy_net_replay Kernel.Proofs.CopyNetRx [
  Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert.rxVisitBookedPlan =>
    Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert.rxVisitBookedPlanCopy
] in
  Kernel.Proofs.Direct.SlotModel.NetRow.rxOnlinePlan
