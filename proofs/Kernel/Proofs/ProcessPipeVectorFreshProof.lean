import Kernel.Proofs.ProcessPipeVectorFreshPlans
import Kernel.Proofs.ProcessPipeVectorFreshCuts

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVector

theorem vectorImages (plans : VectorPlans) : VectorImages :=
  imagesOfBodies (@VectorPlans.loggedBodies _ plans)

theorem vectorBound (plans : VectorPlans) (peers : PipeRetry.PeerCarries) : VectorBound :=
  boundOfBodies (@VectorPlans.loggedBodies _ plans) peers

end Kernel.Proofs.Direct.ProcessPipeVector
