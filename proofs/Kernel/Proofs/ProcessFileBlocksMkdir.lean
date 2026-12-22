import Kernel.Proofs.ProcessFileBlocksReplies
import Kernel.Proofs.ProcessFilesMkdirRow

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine Kernel.Proofs.KernelObjects.Ramfs
open FsRun FsRun.Paths
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {m n : Ram} {i : Nat}

theorem CheckedBlocks.create (old : CheckedBlocks m) (hi : i < 256)
    (fr : Frame (OtherRecords i) m n) (holes : ∀ j, j < 2048 → inoBlk n i j = 0) :
    CheckedBlocks n := by
  apply old.retain
  · intro a k ha hk nz
    have ne : a ≠ i := by rintro rfl; exact nz (holes k hk)
    exact ⟨otherBlock hi ha ne fr k hk,fr.load (n := 64) ((otherInode hi ha ne).sub 8 8 (by decide))⟩
  · intro a k _ _ _ lt used
    have := inodeAddr_bounds hi
    have := bitmapAddr_bounds (w := ((inoBlk m a k).toNat-1)/64)
      (by have := pool_size.2.2; omega)
    have eq : bitmapWord n (((inoBlk m a k).toNat-1)/64) =
        bitmapWord m (((inoBlk m a k).toNat-1)/64) := by
      apply fr.load
      refine ⟨by omega,by omega,?_⟩
      intro p lo hi
      unfold OtherRecords Records Window
      omega
    unfold BlkUsed
    rw [eq]
    exact used

variable [Kernel.Proofs.NetworkConfig]

theorem CheckedBlocks.mkdir (step : Regular.MkdirPreserved) :
    Regular.AtResult CheckedBlocks MkdirAt :=
  step (fun fr old => old.read fr) (fun made old => old.create made.bound made.other made.holes)

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
