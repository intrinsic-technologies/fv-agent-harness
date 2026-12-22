import Kernel.Proofs.ProcessFileBlocksCalls
import Kernel.Proofs.ProcessFileBlocksReadv
import Kernel.Proofs.ProcessFileBlocksExit
import Kernel.Proofs.ProcessFileBlocksImage
import Kernel.Proofs.ProcessFileBlocksArch
import Kernel.Proofs.ProcessFileBlocksNumbers
import Kernel.Proofs.ProcessFileBlocksDevices
import Kernel.Proofs.ProcessFileBlocksNetwork

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

private theorem dispatchNumber (r : Nat) (other : r ≠ 1 ∧ r ≠ 3) (small : r < 37) :
    r ∈ [0,4,5,6,8,10,11,12,14,15,28] ∨ r = 2 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨
    r = 25 ∨ r = 31 ∨ r = 32 ∨ r = 33 ∨ r = 36 ∨
    r ∈ [7,9,13,16,17,18,19,20,24,26,27,29,30,34,35] := by
  have table : ∀ k : Fin 37, k.val ≠ 1 ∧ k.val ≠ 3 →
      k.val ∈ [0,4,5,6,8,10,11,12,14,15,28] ∨ k.val = 2 ∨ k.val = 21 ∨
      k.val = 22 ∨ k.val = 23 ∨ k.val = 25 ∨ k.val = 31 ∨ k.val = 32 ∨ k.val = 33 ∨ k.val = 36 ∨
      k.val ∈ [7,9,13,16,17,18,19,20,24,26,27,29,30,34,35] := by decide +kernel
  exact table ⟨r,small⟩ other

theorem blockAtCallOfDispatch [Kernel.Proofs.NetworkConfig] {w : InitialWorld} {e : PlatformEnv}
    {sig : SignalSchedule} {b : PlatformState}
    (start : BlocksAtStart) (writes : WriteRows)
    (path : ProcessPath.Plan) (safe : ProcessFilePool.SafeReply)
    (load : Exec.LoadWith FsRun.Metadata) (context : Exec.ContextWith FsRun.Metadata)
    (cleanup : Exec.CleanupWith FsRun.Metadata)
    (answer : Regular.AfterAnswer CheckedBlocks) (park : Regular.AfterPark CheckedBlocks)
    (image : Regular.AfterFresh CheckedBlocks) (exit : Regular.AfterExit CheckedBlocks)
    (fault : Regular.AfterFault CheckedBlocks)
    (rest : Regular.CallRow CheckedBlocks
      (fun r => r ∈ [7,9,13,16,17,18,19,20,24,26,27,29,30,34,35])) :
    BlockAtCall w e sig b := by
  have keepMetadata : ∀ {m n}, Frame FsRun.Metadata m n → CheckedBlocks m → CheckedBlocks n :=
    fun fr old => old.frame fr
  have read : ∀ {m n}, Frame SlotModel.SysSeek.ReadByte m n → CheckedBlocks m → CheckedBlocks n :=
    fun fr old => old.read fr
  have scalar : Regular.ScalarRow CheckedBlocks := Regular.scalar CheckedBlocks.replyFrame answer
  have file : FileRows := CheckedBlocks.fileHandlers path answer park
  have exec : Regular.CallRow CheckedBlocks (fun n => n = 23) :=
    CheckedBlocks.execRow path safe load context cleanup answer image exit
  intro pid t booted covered issued
  refine blockAtCall start writes ?_ (CheckedBlocks.faults fault) booted covered issued
  intro world env signals boot j i n ip l ent call other cov next old
  by_cases small : (regRax (Checked.Execution.traceWith env signals boot j).cpu).toNat < 37
  · rcases dispatchNumber _ other small with nr | nr | nr | nr | nr | nr | nr | nr | nr | nr | nr
    · exact file ent call nr cov next old
    · exact CheckedBlocks.readv answer park ent call nr cov next old
    · exact Regular.archRow keepMetadata answer ent call nr cov next old
    · exact CheckedBlocks.forkRow answer ent call nr cov next old
    · exact exec ent call nr cov next old
    · exact CheckedBlocks.exitRow exit ent call nr cov next old
    · exact Regular.getpidRow keepMetadata answer ent call nr cov next old
    · exact Regular.clockRow read scalar ent call nr cov next old
    · exact Regular.randomRow read scalar ent call nr cov next old
    · exact Regular.serviceRows read answer ent call (.inr nr) cov next old
    · exact rest ent call nr cov next old
  exact Regular.unknownRow keepMetadata answer ent call (Nat.le_of_not_lt small) cov next old

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
