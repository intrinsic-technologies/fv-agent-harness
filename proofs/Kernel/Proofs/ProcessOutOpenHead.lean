import Kernel.Proofs.ProcessOutOpenFollow
import Kernel.Proofs.UserCopyReplay

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

copy_replay Kernel.Proofs.OutOpenReplay [
  Kernel.Proofs.Registry.PC.PhysicalJournal.above => Kernel.Proofs.Direct.ProcessOutside.OpenVisit.above,
  Kernel.Proofs.Registry.PC.Journal.kept => Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Journal,
  Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.ReleaseAll =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Release,
  Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.release_area =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.area,
  Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.widen_kept =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.widen,
  Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.OpenPhys =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.check,
  Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.relStepRP =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.relStepRP,
  Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.relStepP =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.relStepP
] in
  Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.headA
  Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.splitExit
  Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.existsPlanP
  Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.scanPlanP
  Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.enospcPlanP
  Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.OpenNamed.ret
