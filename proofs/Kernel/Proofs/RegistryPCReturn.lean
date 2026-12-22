import Kernel.Proofs.RegistryPCRule
import Kernel.Proofs.ScheduleRunSanitize

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

registry_pc Schedule.first_pick
registry_pc SlotModel.Schedule.initial_return

end Kernel.Proofs.Registry.PC
