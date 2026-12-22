import Kernel.Proofs.ProcessOutsideVmMapPlan
import Kernel.Proofs.ProcessOutsideVmRun

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

copy_replay Kernel.Proofs.OutsideVM [
  Kernel.Proofs.Direct.NetRun.DenialVisit.Widen => Kernel.Proofs.Direct.ProcessOutside.VmProof.Wide,
  Kernel.Proofs.Direct.NetRun.DenialVisit.Widen.input => Kernel.Proofs.Direct.ProcessOutside.VmProof.Wide.input,
  Kernel.Proofs.Registry.PC.PhysicalJournal.above => Kernel.Proofs.Direct.ProcessOutside.VmProof.above,
  Kernel.Proofs.Registry.PC.PhysicalJournal.brkAvoid => Kernel.Proofs.Direct.ProcessOutside.VmProof.brkAvoid,
  Kernel.Proofs.Registry.PC.PhysicalJournal.countAvoidAny => Kernel.Proofs.Direct.ProcessOutside.VmProof.countAvoidAny,
  Kernel.Proofs.Registry.PC.PhysicalJournal.cellAvoid => Kernel.Proofs.Direct.ProcessOutside.VmProof.cellAvoid,
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.leafVm => Kernel.Proofs.Direct.ProcessOutside.VmProof.leafVm,
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.histVm => Kernel.Proofs.Direct.ProcessOutside.VmProof.histVm,
  Kernel.Proofs.Direct.SlotModel.Selected.MapPhysTickS => Kernel.Proofs.Direct.SlotModel.Selected.vmPage,
  Kernel.Proofs.Direct.SlotModel.Selected.MapHugePhysTickS => Kernel.Proofs.Direct.SlotModel.Selected.vmHuge,
  Kernel.Proofs.Direct.SlotModel.Selected.mapCheckedPhysS => Kernel.Proofs.Direct.SlotModel.Selected.vmPagePlan,
  Kernel.Proofs.Direct.SlotModel.Selected.mapHugeCheckedPhysS => Kernel.Proofs.Direct.SlotModel.Selected.vmHugePlan
] in
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.pearlyJ
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.phugeJ
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.pgrowBody
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.psmallBody
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.phugeBody
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.pfreeBody
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.ppageBody
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PGrowAll
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PMmapAll
