import Kernel.Proofs.RegistryPCMixed
import Kernel.Proofs.NicAdminProbeSetup
import Kernel.Proofs.FlowCertZero
import Kernel.Proofs.FlowCertHostWrite

namespace Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

registry_mixed NicAdmin.Probe.setup_caps
registry_mixed NicAdmin.Probe.setup_status
registry_mixed FlowCert.dmaZeroPagePath
registry_mixed FlowCert.hostPrefix
registry_mixed FlowCert.hostSuffix

end Kernel.Proofs.Registry.PC
