import Kernel.Proofs.NicExecDirectionRule
import Kernel.Proofs.RegistryPCProbe

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

nic_direction NicAdmin.Probe.setup_caps
nic_direction NicAdmin.Probe.setup_status

end Kernel.Proofs.Direct.LoaderBoundary.Direction
