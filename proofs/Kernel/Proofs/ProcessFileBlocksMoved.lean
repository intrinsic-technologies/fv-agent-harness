import Kernel.Proofs.ProcessFileBlocksAllocate
import Kernel.Proofs.ProcessFileBlocksFrame

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.Ramfs
open FsRun SlotModel.RamfsWrite SlotModel.ColdGuardWrite
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m r : Ram} {i k j n : Nat} {off len : Addr}

theorem Owned.frame (old : Owned m) (fs : RamfsInv poolWords m) (fr : Frame Metadata m r) :
    Owned r := by
  refine old.retain fs.blk (fun _ _ ha hl _ => modelSlot fr ha hl) ?_
  intro a l _ _ _ lt used
  have bound := bitmapAddr_bounds (w := ((inoBlk m a l).toNat-1)/64)
    (by have := pool_size.2.2; omega)
  have eq : bitmapWord r (((inoBlk m a l).toNat-1)/64) =
      bitmapWord m (((inoBlk m a l).toNat-1)/64) :=
    fr.load ⟨by omega,by omega,fun _ _ _ => .inr (by omega)⟩
  unfold BlkUsed
  rw [eq]
  exact used

theorem Owned.rounds (old : Owned m) (fs : RamfsInv poolWords m) (hi : i < 256)
    (room : off.toNat + len.toNat ≤ 0x800000) (path : Rounds i off len m k r j n) :
    Owned r ∧ RamfsInv poolWords r := by
  induction path with
  | complete => exact ⟨old,fs⟩
  | short => exact ⟨old,fs⟩
  | step more pick _ ih =>
    have idx := blockBound room more
    exact ih (old.getBlock fs hi idx pick) (fsGetBlock fs hi idx pick)

theorem Owned.storeSize (old : Owned m) (fs : RamfsInv poolWords m)
    (hi : i < 256) (v : Addr) : Owned (memStore m (inodeAddr i + 8) v) := by
  have := inodeAddr_bounds hi
  have si : (inodeAddr i + 8).toNat = (inodeAddr i).toNat + 8 :=
    fieldAddr_toNat hi (c := 8) (by decide)
  refine old.retain fs.blk ?_ ?_
  · intro a k ha hk _
    have := inodeAddr_bounds ha
    have := blkAddr_bounds ha hk
    exact load_store_apart m v (by omega)
      (tables_apart_header hi si (by decide) a k ha hk) (by omega) (by decide)
  · intro a l _ _ _ lt used
    have := bitmapAddr_bounds (w := ((inoBlk m a l).toNat-1)/64)
      (by have := pool_size.2.2; omega)
    unfold BlkUsed bitmapWord
    rw [KernelObjects.Ramfs.memLoad_memStore_apart _ _ (by omega) (by omega) (by omega)]
    exact used

theorem Owned.afterChange (old : Owned m) (fs : RamfsInv poolWords m) (change : Change m r) :
    Owned r := by
  cases change with
  | unchanged fr => exact old.frame fs fr
  | @ran i off len t k cost hi room fit path fr =>
    obtain ⟨own,inv⟩ := old.rounds fs hi room path
    unfold resized at fr
    split at fr
    · exact own.frame inv fr
    · have endPos : (off + bump k).toNat = off.toNat + k := addr_sum _ _ (by omega)
      exact (own.storeSize inv hi _).frame (inv.store_size hi _ (by omega)) fr

theorem Owned.moved (old : Owned m) (fs : RamfsInv poolWords m) (move : Moved m r) :
    Owned r := by
  obtain ⟨t,fr,change⟩ := move
  exact (old.frame fs fr).afterChange (RamfsInv.of_agreeOn (metadata_agreement fr) fs) change

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
