import Kernel.Proofs.ProcessOutsideNetRxDown
import Kernel.Proofs.ProcessOutsideNetRxTick

namespace Kernel.Proofs.Direct.ProcessOutside.Net
open X86.Machine Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem counterFree (p : Addr) (hp : RunService.CounterBytes p) :
    ¬ Wide Registry.PC.Journal.kept p := by
  rintro (old|inode)
  · exact SlotModel.NetRun.Rx.counterFree p hp old
  unfold RunService.CounterBytes Window at hp
  unfold FsRun.Metadata Window at inode
  omega

outside_cost Kernel.Proofs.OutsideNet [
  Kernel.Proofs.Registry.PC.Avoid.followOther => Kernel.Proofs.Direct.ProcessOutside.Net.followOther,
  Kernel.Proofs.Direct.SlotModel.NetRow.rxPollTyped => Kernel.Proofs.Direct.ProcessOutside.Net.pollTick,
  Kernel.Proofs.Direct.SlotModel.NetRow.rxFields => Kernel.Proofs.Direct.ProcessOutside.Net.fields,
  Kernel.Proofs.Direct.SlotModel.NetRow.rxFilterPlan => Kernel.Proofs.Direct.ProcessOutside.Net.filterPlan,
  Kernel.Proofs.Direct.SlotModel.NetRow.rxPayloadFramePlan => Kernel.Proofs.Direct.ProcessOutside.Net.payload
] in Kernel.Proofs.Direct.SlotModel.NetRow.rxProbeTyped
     Kernel.Proofs.Direct.SlotModel.NetRow.RxProbe.inspect
     Kernel.Proofs.Direct.SlotModel.NetRow.rxFilterMaskPlan
     Kernel.Proofs.Direct.SlotModel.NetRow.rxDropArm
     Kernel.Proofs.Direct.SlotModel.NetRow.rxPayloadArm

outside_cost Kernel.Proofs.OutsideNet [
  Kernel.Proofs.Direct.NetRun.DenialVisit.Widen => Kernel.Proofs.Direct.ProcessOutside.Net.Wide,
  Kernel.Proofs.Direct.SlotModel.NetRow.RxLeaf => Kernel.Proofs.Direct.SlotModel.NetRow.RxLeaf,
  Kernel.Proofs.Direct.SlotModel.NetRow.RxProbeTick => Kernel.Proofs.Direct.SlotModel.NetRow.RxProbeTick,
  Kernel.Proofs.Direct.SlotModel.NetRow.RxRefillTick => Kernel.Proofs.Direct.SlotModel.NetRow.RxRefillTick,
  Kernel.Proofs.Direct.SlotModel.NetRow.rxKeepRefill => Kernel.Proofs.Direct.SlotModel.NetRow.rxKeepRefill,
  Kernel.Proofs.Direct.SlotModel.NetRow.rxCallFree => Kernel.Proofs.Direct.ProcessOutside.Net.rxCallFree,
  Kernel.Proofs.Direct.SlotModel.NetRun.Rx.counterFree => Kernel.Proofs.Direct.ProcessOutside.Net.counterFree,
  Kernel.Proofs.Direct.SlotModel.NetRow.rxReadEnds => Kernel.Proofs.Direct.ProcessOutside.Net.readEnds,
  Kernel.Proofs.Direct.SlotModel.NetRow.rxDescriptorPlan => Kernel.Proofs.Direct.ProcessOutside.Net.descriptor
] in Kernel.Proofs.Direct.SlotModel.NetRow.RxInspected.prepare
     Kernel.Proofs.Direct.SlotModel.NetRow.rxRefillPlan

outside_cost Kernel.Proofs.OutsideNet [
  Kernel.Proofs.Direct.SlotModel.NetRow.rxDoorbellPlan => Kernel.Proofs.Direct.ProcessOutside.Net.doorbell
] in Kernel.Proofs.Direct.SlotModel.NetRow.RxProbe.reachFilter
     Kernel.Proofs.Direct.SlotModel.NetRow.rxRepostPlan
     Kernel.Proofs.Direct.SlotModel.NetRow.rxOnlinePlan

end Kernel.Proofs.Direct.ProcessOutside.Net
