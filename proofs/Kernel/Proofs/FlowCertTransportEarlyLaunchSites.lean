import Kernel.Proofs.ScheduleRunParkInstallReplay
import Kernel.Proofs.RunGuardPhysicalReload
import Kernel.Proofs.RegistryPCStartUser

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early.Launch
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

scan_journal Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.Schedule.boot_to_restore
leaf_journal SlotModel.Schedule.initial_return

end Kernel.Proofs.Direct.NetRun.Early.Launch
