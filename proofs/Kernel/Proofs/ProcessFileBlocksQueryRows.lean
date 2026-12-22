import Kernel.Proofs.ProcessFileBlocksReplies
import Kernel.Proofs.ProcessFileRegularScalar
import Kernel.Proofs.ProcessFileBlocksQueries
import Kernel.Proofs.ProcessFileBlocksFstat
import Kernel.Proofs.ProcessFileBlocksGetcwd

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

private theorem queryCases {r : Nat}
    (h : r ∈ [7,9,13,16,17,18,19,20,24,26,27,29,30,34,35]) :
    r = 7 ∨ r = 9 ∨ r = 17 ∨ r = 29 ∨ r ∈ [13,16,18,19,20,24,26,27,30,34,35] := by
  by_cases a : r = 7
  · exact .inl a
  by_cases b : r = 9
  · exact .inr (.inl b)
  by_cases c : r = 17
  · exact .inr (.inr (.inl c))
  by_cases d : r = 29
  · exact .inr (.inr (.inr (.inl d)))
  refine .inr (.inr (.inr (.inr ?_)))
  simpa only [List.mem_cons,a,b,c,d,false_or] using h

theorem CheckedBlocks.queryRows [Kernel.Proofs.NetworkConfig] (answer : Regular.AfterAnswer CheckedBlocks)
    (rest : Regular.CallRow CheckedBlocks (fun r => r ∈ [13,16,18,19,20,24,26,27,30,34,35])) :
    Regular.CallRow CheckedBlocks (fun r => r ∈ [7,9,13,16,17,18,19,20,24,26,27,29,30,34,35]) := by
  have keepMetadata : ∀ {m n}, Frame FsRun.Metadata m n → CheckedBlocks m → CheckedBlocks n :=
    fun fr old => old.frame fr
  have read : ∀ {m n}, Frame SlotModel.SysSeek.ReadByte m n → CheckedBlocks m → CheckedBlocks n :=
    fun fr old => old.read fr
  have scalar : Regular.ScalarRow CheckedBlocks := Regular.scalar CheckedBlocks.replyFrame answer
  intro w e sig b j i n ip l ent call num cov next old
  rcases queryCases num with nr | nr | nr | nr | nr
  · exact Regular.fstatRow read answer scalar ent call nr cov next old
  · exact Regular.lstatRow keepMetadata answer scalar ent call nr cov next old
  · exact Regular.getcwdRow read scalar ent call nr cov next old
  · exact Regular.fcntlRow keepMetadata answer ent call nr cov next old
  exact rest ent call nr cov next old

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
