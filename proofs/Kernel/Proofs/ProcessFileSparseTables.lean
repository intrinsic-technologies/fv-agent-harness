import Kernel.Proofs.ProcessFileSparseVector
import Kernel.Proofs.ProcessFileSparseRetry
import Kernel.Proofs.ProcessFileRegularScalar
import Kernel.Proofs.ProcessFileRegularPark
import Kernel.Proofs.ProcessFilesWriteLeafRetryProof
import Kernel.Proofs.ProcessOutVectorRecords

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open Regular
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem vectorTables (lift : ProcessOutside.LiftRecords Tables) :
    ProcessOutside.VectorMoves Tables :=
  lift tablePlan Tables.framed

theorem writeTables (answer : AfterAnswer Tables) (park : AfterPark Tables) :
    CallRow Tables (fun nr => nr = 1) :=
  callRow (Regular.scalar Tables.replyFrame answer)
    (Regular.blocked Tables.wakeFrame park) tablesAtResult

theorem writevTables (lift : ProcessOutside.LiftRecords Tables)
    (answer : AfterAnswer Tables) (park : AfterPark Tables) :
    CallRow Tables (fun nr => nr = 3) :=
  vectorCallRow Tables.replyFrame (vectorTables lift)
    (Regular.scalar Tables.replyFrame answer) (Regular.blocked Tables.wakeFrame park)

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
