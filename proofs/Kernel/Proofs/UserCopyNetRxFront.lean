import Kernel.Proofs.UserCopyNetReplay
import Kernel.Proofs.UserCopyNetRxLoad
import Kernel.Proofs.UserCopyNetRxSites
import Kernel.Proofs.UserCopyNetRxSqPlan
import Kernel.Proofs.HighCopyIngressNetRxDown

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

copy_net_replay Kernel.Proofs.CopyNetRx [
  Kernel.Proofs.Direct.SlotModel.NetRun.Rx.RxStamp => Kernel.Proofs.Direct.SlotModel.NetRun.Rx.RxStampCopy,
  Kernel.Proofs.Direct.SlotModel.NetRun.Rx.tailRead => Kernel.Proofs.Direct.SlotModel.NetRun.Rx.tailReadCopy,
  Kernel.Proofs.Direct.SlotModel.NetRow.rxPollTyped => Kernel.Proofs.Direct.SlotModel.NetRow.rxPollTypedCopy,
  Kernel.Proofs.Direct.SlotModel.NetRow.rxFields => Kernel.Proofs.Direct.SlotModel.NetRow.rxFieldsCopy,
  Kernel.Proofs.Direct.SlotModel.NetRow.rxReadEnds => Kernel.Proofs.Direct.SlotModel.NetRow.rxReadEndsCopy,
  Kernel.Proofs.Direct.SlotModel.NetRow.rxFilterPlan => Kernel.Proofs.Direct.SlotModel.NetRow.rxFilterPlanCopy,
  Kernel.Proofs.Direct.SlotModel.NetRow.rxDescriptorPlan => Kernel.Proofs.Direct.SlotModel.NetRow.rxDescriptorPlanCopy,
  Kernel.Proofs.Direct.SlotModel.NetRow.rxDoorbellPlan => Kernel.Proofs.Direct.SlotModel.NetRow.rxDoorbellPlanCopy
] in
  Kernel.Proofs.Direct.SlotModel.NetRow.rxProbeTyped
  Kernel.Proofs.Direct.SlotModel.NetRow.RxProbe.reachFilter
  Kernel.Proofs.Direct.SlotModel.NetRow.rxFilterMaskPlan
  Kernel.Proofs.Direct.SlotModel.NetRow.rxDropArm
  Kernel.Proofs.Direct.SlotModel.NetRow.rxRepostPlan
  Kernel.Proofs.Direct.SlotModel.NetRow.RxProbe.missLeaf
  Kernel.Proofs.Direct.SlotModel.NetRow.RxHitResult.replyLeaf
  Kernel.Proofs.Direct.SlotModel.NetRow.rxDownPlan
