import Kernel.Proofs.ProcessSetupExitDispatch
import Kernel.Proofs.ProcessSetupVectorReply
import Kernel.Proofs.ProcessSetupNet

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
set_option autoImplicit false

theorem serviceExit : ServiceExit := serviceExitOf serviceNonblocking serviceNet

end Kernel.Proofs.Direct.ProcessSetup
