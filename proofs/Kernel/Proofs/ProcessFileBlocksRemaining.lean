import Kernel.Proofs.ProcessFileBlocksDirectory
import Kernel.Proofs.ProcessFileBlocksPipeRow
import Kernel.Proofs.ProcessFileBlocksVm
import Kernel.Proofs.ProcessFileBlocksQueryRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 480000

theorem CheckedBlocks.remainingRows (answer : Regular.AfterAnswer CheckedBlocks)
    (rest : Regular.CallRow CheckedBlocks (fun r => r ∈ [24,26,30,34,35])) :
    Regular.CallRow CheckedBlocks (fun r => r ∈ [7,9,13,16,17,18,19,20,24,26,27,29,30,34,35]) := by
  have vm : Regular.CallRow CheckedBlocks (fun r => r = 18 ∨ r = 19 ∨ r = 20) :=
    Regular.vmRow (P := CheckedBlocks) (fun fr old => old.read fr) answer
  have pipe : Regular.CallRow CheckedBlocks (fun r => r = 27) :=
    Regular.pipe2Metadata (P := CheckedBlocks) (fun fr old => old.frame fr) answer
  apply CheckedBlocks.queryRows answer
  intro w e sig b j i n ip l ent call num cov next old
  simp only [List.mem_cons,List.not_mem_nil,or_false] at num
  rcases num with r | r | r | r | r | r | r | r | r | r | r
  · exact CheckedBlocks.rmdirRow answer ent call r cov next old
  · exact CheckedBlocks.chdirRow answer ent call r cov next old
  · exact vm ent call (.inl r) cov next old
  · exact vm ent call (.inr (.inl r)) cov next old
  · exact vm ent call (.inr (.inr r)) cov next old
  · exact rest ent call (by rw [r]; decide) cov next old
  · exact rest ent call (by rw [r]; decide) cov next old
  · exact pipe ent call r cov next old
  · exact rest ent call (by rw [r]; decide) cov next old
  · exact rest ent call (by rw [r]; decide) cov next old
  exact rest ent call (by rw [r]; decide) cov next old

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
