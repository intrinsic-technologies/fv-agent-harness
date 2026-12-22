import Kernel.Proofs.ProcessOutsideTrapKeep

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

copy_replay Kernel.Proofs.OutsideTrap [
  Kernel.Proofs.Registry.PC.FaultLeaf.Keep => Kernel.Proofs.Direct.ProcessOutside.Fault.Keep
] in Kernel.Proofs.Registry.PC.FaultLeaf.Landing
  Kernel.Proofs.Registry.PC.FaultLeaf.Land.SlotModel.TrapLanding.Protection.push

outside_landing number pad low high copy

copy_replay Kernel.Proofs.OutsideTrap [
  Kernel.Proofs.Direct.NetRun.DenialVisit.PassiveBytes => Kernel.Proofs.Direct.ProcessOutside.Fault.Extra,
  Kernel.Proofs.Registry.PC.FaultLeaf.Keep => Kernel.Proofs.Direct.ProcessOutside.Fault.Keep,
  Kernel.Proofs.Registry.PC.FaultLeaf.keepInput => Kernel.Proofs.Direct.ProcessOutside.Fault.keepInput,
  Kernel.Proofs.Registry.PC.FaultLeaf.Dispatch.SlotModel.FaultDispatch.Journal.stack =>
    Kernel.Proofs.Direct.ProcessOutside.Fault.stack
] in Kernel.Proofs.Direct.RunGuardCold.registeredTrapLeaf
  Kernel.Proofs.Direct.RunGuardCold.landFiles
  Kernel.Proofs.Direct.RunGuardCold.dispatchFiles
