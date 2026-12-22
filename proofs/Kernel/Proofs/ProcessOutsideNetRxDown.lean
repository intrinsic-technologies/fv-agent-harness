import Kernel.Proofs.ProcessOutsideNetLeaf
import Kernel.Proofs.ProcessOutsideNetwork

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Net
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

outside_cost Kernel.Proofs.OutsideNet [
  Kernel.Proofs.Registry.PC.Avoid.followOther => Kernel.Proofs.Direct.ProcessOutside.Net.followOther
] in Kernel.Proofs.Direct.SlotModel.NetRow.rxDownPlan
     Kernel.Proofs.Direct.SlotModel.NetRow.rxFollowReading
     Kernel.Proofs.Direct.SlotModel.NetRow.RxProbe.missLeaf
     Kernel.Proofs.Direct.SlotModel.NetRow.RxHitResult.replyLeaf
     Kernel.Proofs.Direct.SlotModel.NetRow.rxDiscardPlan

end Kernel.Proofs.Direct.ProcessOutside.Net
