import Kernel.Proofs.ProcessSetupScalarCases
import Kernel.Proofs.ProcessSetupVectorReply

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
set_option autoImplicit false

theorem serviceScalar : ServiceScalar :=
  serviceScalarOf dispatchTables serviceReply serviceNonblocking

end Kernel.Proofs.Direct.ProcessSetup
