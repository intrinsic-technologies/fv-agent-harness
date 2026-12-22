import Kernel.Proofs.ProcessFileRegularLiveIO
import Kernel.Proofs.ProcessFileRegularReadRetry
import Kernel.Proofs.ProcessFileRegularReadvRow
import Kernel.Proofs.ProcessFileRegularReadvTop
import Kernel.Proofs.ProcessFileSparseRetry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
set_option autoImplicit false

theorem retryReadParents : RetryRow Parents 0 :=
  readRetry (P := Parents) (fun _ change old => old.metadata change.keep) readParents

theorem retryWriteParents : RetryRow Parents 1 :=
  WriteLeaf.scalarRetry (P := Parents) WriteLeaf.movePlan Parents.moved

theorem retryReadvParents : RetryRow Parents 2 :=
  readvRetry (P := Parents) readvMotion (fun _ change old => old.metadata change.keep)

theorem retryWritevParents : RetryRow Parents 3 :=
  WriteLeaf.vectorRetry vectorMovesParents

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
