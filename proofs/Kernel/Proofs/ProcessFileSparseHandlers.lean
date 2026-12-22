import Kernel.Proofs.ProcessFileSparseVector
import Kernel.Proofs.ProcessFileSparseRetry
import Kernel.Proofs.ProcessFileRegularScalar
import Kernel.Proofs.ProcessFileRegularPark
import Kernel.Proofs.ProcessFilesWriteLeafDispatch
import Kernel.Proofs.ProcessOutVectorMoves

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem writeRows (lift : ProcessOutside.LiftMoves Moved CheckedBlocks)
    (moves : MovePlan) (scalar : Regular.ScalarRow CheckedBlocks)
    (blocked : Regular.BlockedRow CheckedBlocks) : WriteRows :=
  writeRowsWithVector lift moves scalar blocked
    (callRow scalar blocked (atResultOfMoved (fun old fs move => CheckedBlocks.moved old fs move)))

theorem CheckedBlocks.retryWrite : Regular.RetryRow CheckedBlocks 1 :=
  scalarRetry movePlan (fun old fs move => CheckedBlocks.moved old fs move)

theorem CheckedBlocks.retryWritev : Regular.RetryRow CheckedBlocks 3 :=
  vectorRetry (vectorBlocks ProcessOutside.liftMoves movePlan)

theorem CheckedBlocks.writes (answer : Regular.AfterAnswer CheckedBlocks)
    (park : Regular.AfterPark CheckedBlocks) : WriteRows :=
  writeRows ProcessOutside.liftMoves movePlan
    (Regular.scalar CheckedBlocks.replyFrame answer)
    (Regular.blocked CheckedBlocks.wakeFrame park)

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
