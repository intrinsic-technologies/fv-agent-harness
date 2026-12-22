import Kernel.Proofs.ProcessFilesChmodBlocksSpec
import Kernel.Proofs.ProcessFilesChmodDelta
import Kernel.Proofs.ProcessFilesChmodPreserved
import Kernel.Proofs.ProcessFileBlocksFrame

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun.FamilyFiles (chmodUpdate chmodPosition)
open WriteLeaf (CheckedBlocks)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

theorem chmodBlocksUpdate {m : Ram} {i : Nat} (hi : i < 256) (arg : Addr)
    (old : CheckedBlocks m) : CheckedBlocks (chmodUpdate m i arg) := by
  have data := ChmodData.update (m := m) (arg := arg) hi
  apply old.retain
  · intro a k ha hk _
    exact ⟨(data.blk ⟨a,ha⟩ k hk).symm,(data.len ⟨a,ha⟩).symm⟩
  intro a k _ _ _ lt used
  have bits := bitmapAddr_bounds (w := ((inoBlk m a k).toNat-1)/64)
    (by have := FsRun.pool_size.2.2; omega)
  have pos : 0x222ae0 ≤ (inodeAddr i + 16).toNat ∧
      (inodeAddr i + 16).toNat + 4 ≤ 0x4292e0 := chmodPosition hi
  unfold BlkUsed bitmapWord chmodUpdate
  rw [read_past _ _ _ _ _ (by unfold Separate; omega)]
  exact used

theorem chmodBlocks [Kernel.Proofs.NetworkConfig] : ChmodBlocks := by
  refine chmodPreserved (P := CheckedBlocks) ?_ ?_
  · intro m n fr old
    exact old.frame (fr.mono fun _ hp => .inl (.inl hp))
  intro m i hi arg old
  exact chmodBlocksUpdate hi arg old

end Kernel.Proofs.Direct.ProcessFiles.Regular
