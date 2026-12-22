import Kernel.Proofs.ProcessSetupVector
import Kernel.Proofs.ProcessSetupScalarWrite

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
set_option autoImplicit false

theorem serviceVector : ServiceVector := serviceVectorOf scalarFrames

end Kernel.Proofs.Direct.ProcessSetup
