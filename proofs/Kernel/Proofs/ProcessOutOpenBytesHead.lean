import Kernel.Proofs.ProcessOutOpenBytesGuard

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

copy_replay Kernel.Proofs.OutOpenBytes [
  Kernel.Proofs.Direct.Resume.PlanCost =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.Tracked,
  Kernel.Proofs.Direct.Resume.PlanCost.here =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.Tracked.here,
  Kernel.Proofs.Direct.Resume.PlanCost.weaken =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.Tracked.weaken,
  Kernel.Proofs.Direct.RunGuardCold.Cost.bindVariable =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.Tracked.bindVariable,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Release =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.Release,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Journal =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.Journal,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.area =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.area,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.widen =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.widen,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.guardStore =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.guardStore,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.inc =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.inc,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Step =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.Step,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.relStepP =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.relStepP,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.relStepRP =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.relStepRP,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Guard =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.Payload,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Guard.bounds =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.Payload.bounds
] in
  Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.headA
  Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.splitExit
  Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.existsPlanP
  Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.scanPlanP
  Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.enospcPlanP
  Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.afterAllocPlanP
  Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.OpenNamed.ret
  Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Open.Mode.Lift.allocate
  Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Open.Mode.Lift.existingError
  Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Open.Publish.Lift.complete
  Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.restore
