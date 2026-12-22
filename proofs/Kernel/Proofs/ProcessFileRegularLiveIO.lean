import Kernel.Proofs.ProcessFileRegularLiveFrameStores
import Kernel.Proofs.ProcessFileBlocksAllocate
import Kernel.Proofs.ProcessFilesWriteLeafMapped
import Kernel.Proofs.ProcessOutVectorMoves

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.Ramfs
open FsRun SlotModel.RamfsWrite SlotModel.ColdGuardWrite
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m r : Ram} {i k j n : Nat} {off len : Addr}

private theorem getBlockParents (old : Parents m) (fs : RamfsInv poolWords m) (hi : i < 256)
    (idx : blockIndex off k < 2048) (pick : GetBlock i off k m r n) : Parents r := by
  cases pick with
  | present => exact old
  | @fresh u b _ f =>
    have word : probeIdx m u < poolWords :=
      wordIdx_lt (fs.hint.resolve_right (by decide)) f.wordLt
    have := bitmapAddr_bounds (Nat.lt_trans word pool_size.2.2)
    have bit := old.storeOutside (a := bitmapAddr (probeIdx m u))
      ((1#64 <<< b) ||| bitmapWord m (probeIdx m u)) (by omega) (.inr (by omega))
    have marked : Parents (mark m (probeIdx m u) b) :=
      bit.storeOutside (a := 0x4292e8) (bump (probeIdx m u)) (by decide) (.inr (by decide))
    unfold allocation publish
    exact marked.store hi (a := blkAddr i (blockIndex off k)) (off := 104 + 4 * blockIndex off k)
      (blockEntry (64 * probeIdx m u + b)) (blkAddr_toNat' hi idx)
      (by omega) (.inr (.inr (by omega)))

private theorem roundsParents (old : Parents m) (fs : RamfsInv poolWords m) (hi : i < 256)
    (room : off.toNat + len.toNat ≤ 0x800000) (path : Rounds i off len m k r j n) :
    Parents r := by
  induction path with
  | complete => exact old
  | short => exact old
  | step more pick _ ih =>
    have idx := blockBound room more
    exact ih (getBlockParents old fs hi idx pick) (WriteLeaf.fsGetBlock fs hi idx pick)

theorem Parents.moved (old : Parents m) (fs : RamfsInv poolWords m)
    (move : WriteLeaf.Moved m r) : Parents r := by
  obtain ⟨t,fr,change⟩ := move
  have start := old.metadata fr
  cases change with
  | unchanged same => exact start.metadata same
  | @ran i off len u k cost hi room _ path after =>
    have inv := RamfsInv.of_agreeOn (metadata_agreement fr) fs
    have before := roundsParents start inv hi room path
    unfold WriteLeaf.resized at after
    split at after
    · exact before.metadata after
    · have addr : (inodeAddr i + 8).toNat = (inodeAddr i).toNat + 8 :=
        fieldAddr_toNat hi (c := 8) (by decide)
      exact (before.store hi (off + bump k) addr (by decide) (.inl (by decide))).metadata after

variable [Kernel.Proofs.NetworkConfig]

theorem vectorMovesParents : ProcessOutside.VectorMoves Parents :=
  ProcessOutside.liftMoves (M := WriteLeaf.Moved) (P := Parents) WriteLeaf.movePlan
    (fun fr old => old.metadata fr) Parents.moved

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
