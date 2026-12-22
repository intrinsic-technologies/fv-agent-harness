import Kernel.Proofs.ProcessPipeUnselectedRegular

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVector

def RegularVector : Prop := ProcessPipeCall.RegularFreshWrite 3

end Kernel.Proofs.Direct.ProcessPipeVector
