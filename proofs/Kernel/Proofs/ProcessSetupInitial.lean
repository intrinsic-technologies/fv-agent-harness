import Kernel.Proofs.ProcessSetupInitialDispatch
import Kernel.Proofs.SetupPath
import Kernel.Proofs.ProcessSetupScalar
import Kernel.Proofs.ProcessSetupVectorClosed
import Kernel.Proofs.ProcessSetupVMProof
import Kernel.Proofs.ProcessSetupExit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
set_option autoImplicit false

theorem readyAtFirstCall : ReadyAtFirstCall :=
  readyAtFirstCallOf servicePath serviceScalar serviceVector serviceVM serviceExit serviceTrap

end Kernel.Proofs.Direct.ProcessSetup
