import Kernel.Proofs.ProcessFileBlocksDispatch
import Kernel.Proofs.ProcessFileBlocksRemaining
import Kernel.Proofs.ProcessFileBlocksNetwork
import Kernel.Proofs.ProcessFileBlocksKill
import Kernel.Proofs.ProcessFileBlocksPoll
import Kernel.Proofs.ProcessFilesDomainWait
import Kernel.Proofs.ProcessFilePoolReply

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem blockAtCallOfHandlers {w : InitialWorld} {e : PlatformEnv}
    {sig : SignalSchedule} {b : PlatformState}
    (start : BlocksAtStart) (writes : WriteRows)
    (path : ProcessPath.Plan) (load : Exec.LoadWith FsRun.Metadata)
    (context : Exec.ContextWith FsRun.Metadata) (cleanup : Exec.CleanupWith FsRun.Metadata)
    (answer : Regular.AfterAnswer CheckedBlocks) (park : Regular.AfterPark CheckedBlocks)
    (image : Regular.AfterFresh CheckedBlocks) (exit : Regular.AfterExit CheckedBlocks)
    (fault : Regular.AfterFault CheckedBlocks) : BlockAtCall w e sig b := by
  have read : ∀ {m n}, Frame SlotModel.SysSeek.ReadByte m n → CheckedBlocks m → CheckedBlocks n :=
    fun fr old => old.read fr
  have wait : Regular.CallRow CheckedBlocks (fun r => r = 24) :=
    Regular.waitRow read CheckedBlocks.replyFrame CheckedBlocks.wakeFrame answer park
  have poll : Regular.CallRow CheckedBlocks (fun r => r = 30) :=
    Regular.pollRow read CheckedBlocks.replyFrame CheckedBlocks.wakeFrame answer park
  have service : Regular.CallRow CheckedBlocks (fun r => (r = 34 ∨ r = 35) ∨ r = 36) :=
    Regular.serviceRows read answer
  intro pid t booted covered issued
  refine blockAtCallOfDispatch start writes path ProcessFilePool.safeReply load context cleanup
    answer park image exit fault (CheckedBlocks.remainingRows answer ?_) booted covered issued
  intro world env signals boot j i n ip l ent call num cov next old
  simp only [List.mem_cons,List.not_mem_nil,or_false] at num
  rcases num with h | h | h | h
  · exact wait ent call h cov next old
  · exact CheckedBlocks.killRow answer ent call h cov next old
  · exact poll ent call h cov next old
  exact service ent call (.inl h) cov next old

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
