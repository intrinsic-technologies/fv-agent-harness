import Kernel.Proofs.ProcessOutsideForkDriver
import Kernel.Proofs.ProcessOutsideForkLeaf
import Kernel.Proofs.ProcessOutsideForkReject
import Kernel.Proofs.FamilyForkLocalChosen

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

copy_replay Kernel.Proofs.OutsideForkChosen [
  Kernel.Proofs.Direct.Resume.PlanCost => Kernel.Proofs.Direct.ProcessOutside.Fork.Cost,
  Kernel.Proofs.Direct.Resume.PlanCost.here => Kernel.Proofs.Direct.ProcessOutside.Fork.Cost.here,
  Kernel.Proofs.Direct.Resume.PlanCost.bind => Kernel.Proofs.Direct.ProcessOutside.Fork.Cost.bind,
  Kernel.Proofs.Direct.Resume.PlanCost.map => Kernel.Proofs.Direct.ProcessOutside.Fork.Cost.map,
  Kernel.Proofs.Direct.Resume.PlanCost.history => Kernel.Proofs.Direct.ProcessOutside.Fork.Cost.history,
  Kernel.Proofs.Direct.Resume.PlanCost.weaken => Kernel.Proofs.Direct.ProcessOutside.Fork.Cost.weaken,
  Kernel.Proofs.Direct.RunGuardCold.Cost.bindVariable =>
    Kernel.Proofs.Direct.ProcessOutside.Fork.Cost.bindVariable,
  Kernel.Proofs.Direct.SlotModel.SysTransition.IssuedCall.entryDriverChecked =>
    Kernel.Proofs.Direct.ProcessOutside.Fork.entry,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.follow =>
    Kernel.Proofs.Direct.ProcessOutside.Fork.follow,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed.fork_route =>
    Kernel.Proofs.Direct.ProcessOutside.Fork.Route.fork_route,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.journalLeaf =>
    Kernel.Proofs.Direct.ProcessOutside.Fork.journalLeaf,
  Kernel.Proofs.Registry.PC.PhysicalJournal.Cert =>
    Kernel.Proofs.Registry.PC.ForkJournal.Cert,
  Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.ProcessRun.ForkEntry.search =>
    Kernel.Proofs.Registry.PC.ForkJournal.Checked.SlotModel.ProcessRun.ForkEntry.search,
  Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.ProcessRun.ForkEntry.exhausted =>
    Kernel.Proofs.Registry.PC.ForkJournal.Checked.SlotModel.ProcessRun.ForkEntry.exhausted,
  Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.ProcessRun.ForkAtTarget.choose =>
    Kernel.Proofs.Registry.PC.ForkJournal.Checked.SlotModel.ProcessRun.ForkAtTarget.choose,
  Kernel.Proofs.Direct.Schedule.Family.forkSaveRx =>
    Kernel.Proofs.Direct.ProcessOutside.Fork.saveRx,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.rejectTame =>
    Kernel.Proofs.Direct.ProcessOutside.Fork.reject
] in Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.forkChosenLocal
