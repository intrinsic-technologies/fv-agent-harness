import Kernel.Proofs.ProcessFileBlocksMoved
import Kernel.Proofs.ProcessFileSparseMoved
import Kernel.Proofs.ProcessFileSparseRows

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {m r : Ram}

theorem Blocks.moved (old : Blocks m) (fs : RamfsInv FsRun.poolWords m)
    (move : Moved m r) : Blocks r :=
  ⟨old.toOwned.moved fs move,Live.moved old.live fs move⟩

theorem CheckedBlocks.moved (old : CheckedBlocks m) (fs : RamfsInv FsRun.poolWords m)
    (move : Moved m r) : CheckedBlocks r :=
  ⟨old.toBlocks.moved fs move,(fsMoved old.live fs move).blk⟩

variable [Kernel.Proofs.NetworkConfig]

theorem writeRowsOf (scalar : Regular.CallRow CheckedBlocks (fun nr => nr = 1))
    (vector : Regular.CallRow CheckedBlocks (fun nr => nr = 3)) : WriteRows := by
  intro w e sig b j i n ip l ent call nr cov next old
  have start : CheckedBlocks _ := ⟨old,ent.src.resources.tables.boot.fs.blk⟩
  rcases nr with one | three
  · exact (scalar ent call one cov next start).toBlocks
  exact (vector ent call three cov next start).toBlocks

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
