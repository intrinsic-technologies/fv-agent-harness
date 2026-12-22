import Kernel.Proofs.ProcessFilesDomainStores
import Kernel.Proofs.ProcessFileBlocksAllocate

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe.Linked (store_frame)
open FsRun SlotModel.RamfsWrite SlotModel.ColdGuardWrite
open WriteLeaf (fsGetBlock Change Moved resized)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m r : Ram} {i k j n : Nat} {off len : Addr}

theorem Domain.block (old : Domain m) (fs : RamfsInv poolWords m) (hi : i < 256)
    (idx : blockIndex off k < 2048) (pick : GetBlock i off k m r n) : Domain r := by
  have put {t : Ram} {j : Nat} (prior : Domain t) (hj : j < 2048) (d : Nat) :
      Domain (publish t i j d) := by
    unfold publish
    exact prior.store hi (a := blkAddr i j) (off := 104 + 4 * j) (blockEntry d)
      (blkAddr_toNat' hi hj) (by omega) (.inr (.inr (by omega)))
  cases pick with
  | present => exact old
  | @fresh u b _ f =>
    have above : probeIdx m u < poolWords :=
      wordIdx_lt (fs.hint.resolve_right (by decide)) f.wordLt
    have bound := bitmapAddr_bounds (Nat.lt_trans above pool_size.2.2)
    have bit := old.outside (store_frame m (bitmapAddr (probeIdx m u))
      ((1#64 <<< b) ||| bitmapWord m (probeIdx m u)) (by omega)) (.inr (by omega))
    have hint : Domain (mark m (probeIdx m u) b) :=
      bit.outside (store_frame _ 0x4292e8 (bump (probeIdx m u)) (by decide)) (.inr (by decide))
    unfold allocation
    exact put hint idx (64*probeIdx m u+b)

theorem Domain.rounds (old : Domain m) (fs : RamfsInv poolWords m) (hi : i < 256)
    (room : off.toNat + len.toNat ≤ 0x800000) (path : Rounds i off len m k r j n) :
    Domain r := by
  induction path with
  | complete => exact old
  | short => exact old
  | step more pick _ ih =>
    have idx := blockBound room more
    exact ih (old.block fs hi idx pick) (fsGetBlock fs hi idx pick)

theorem Domain.moved (old : Domain m) (fs : RamfsInv poolWords m)
    (move : Moved m r) : Domain r := by
  obtain ⟨t,fr,change⟩ := move
  have start := old.frame fr
  have inv := RamfsInv.of_agreeOn (metadata_agreement fr) fs
  cases change with
  | unchanged same => exact start.frame same
  | @ran i off len u k cost hi room _ path after =>
    have before := start.rounds inv hi room path
    unfold resized at after
    split at after
    · exact before.frame after
    · have a : (inodeAddr i + 8).toNat = (inodeAddr i).toNat + 8 :=
        fieldAddr_toNat hi (c := 8) (by decide)
      exact (before.store hi (off + bump k) a (by decide) (.inl (by decide))).frame after

end Kernel.Proofs.Direct.ProcessFiles
