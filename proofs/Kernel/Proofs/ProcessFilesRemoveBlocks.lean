import Kernel.Proofs.ProcessFilesRemoveTransition
import Kernel.Proofs.ProcessFilesRemoveRow
import Kernel.Proofs.ProcessFileBlocksClear

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open WriteLeaf (CheckedBlocks)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem removeBlocks : Regular.AtResult CheckedBlocks RemoveAt := by
  intro w e sig b j i n ip t c _ _ stop old
  rcases stop.transition with fr | ⟨_,x,_,_,before,_,hi,edit,last⟩
  · exact old.frame (fr.mono fun _ hp => .inl (.inl hp))
  have first := (old.frame (before.mono fun _ hp => .inl (.inl hp))).unlink hi
  have after : CheckedBlocks x.ram := by
    rcases edit.2.2 with eq | ⟨_,freed,bits,_,eq⟩
    · rw [eq]
      exact first
    rw [eq]
    exact first.freed hi freed bits
  exact after.frame (last.mono fun _ hp => .inl (.inl hp))

end Kernel.Proofs.Direct.ProcessFiles
