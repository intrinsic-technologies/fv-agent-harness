import Kernel.Proofs.ProcessFileBlocksExec
import Kernel.Proofs.ProcessFileBlocksSchedule
import Kernel.Proofs.ProcessExecCommitRun
import Kernel.Proofs.ProcessExecValidate
import Kernel.Proofs.FileExecResult

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem CheckedBlocks.execRow (resolve : ProcessPath.Plan) (safe : ProcessFilePool.SafeReply)
    (load : Exec.LoadWith FsRun.Metadata) (context : Exec.ContextWith FsRun.Metadata)
    (cleanup : Exec.CleanupWith FsRun.Metadata) (answer : Regular.AfterAnswer CheckedBlocks)
    (image : Regular.AfterFresh CheckedBlocks) (dead : Regular.AfterExit CheckedBlocks) :
    Regular.CallRow CheckedBlocks (fun n => n = 23) := by
  have step : Exec.ToSchedule CheckedBlocks :=
    Exec.scheduleStages load context cleanup CheckedBlocks.execTransfer
  have exit : Exec.AfterExit CheckedBlocks := by
    intro w e sig b j i r x l ent stop cov next lo hi old
    exact dead ent stop.1 stop.2.1 cov next lo hi old
  intro w e sig b j i n ip l ent call nr cov next old
  exact Exec.execRow resolve Exec.validate safe CheckedBlocks.execUnmodified
    CheckedBlocks.execCommit answer (Exec.afterCommit step image exit) ent call nr cov next old

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
