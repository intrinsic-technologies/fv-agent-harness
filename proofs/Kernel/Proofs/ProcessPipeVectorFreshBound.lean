import Kernel.Proofs.BlockedOriginBound

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVector

def VectorBound : Prop := PipeRetry.FreshBound (fun n => n = 2 ∨ n = 3)

end Kernel.Proofs.Direct.ProcessPipeVector
