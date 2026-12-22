import Kernel.Proofs.RegistryPCProbe
import Kernel.Proofs.FlowCertNic
import Kernel.Proofs.FlowCertCalls
import Kernel.Proofs.FlowCertHostPath
import Kernel.Proofs.FlowCertAdminLoops

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

registry_mixed FlowCert.nicPagesPath
registry_mixed FlowCert.setupAttributesGuard
registry_mixed FlowCert.hostPath
registry_mixed FlowCert.adminCopyPath
registry_mixed FlowCert.queueClearPath
registry_mixed FlowCert.queueSetupGuard

end Kernel.Proofs.Registry.PC
