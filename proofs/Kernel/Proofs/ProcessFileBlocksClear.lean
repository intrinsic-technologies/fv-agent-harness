import Kernel.Proofs.ProcessFileBlocksRelease
import Kernel.Proofs.WordCompareOpenTruncEffects
import Kernel.Proofs.WordCompareOpenRollback

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine X86Proofs X86Proofs.Refine
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open Kernel.Proofs.KernelTables.RuntimeInode.Release
open Direct.FsRecovery.Inode (Stack saved Effects saved_frame header_frame Ready)
open SlotModel.FsRecovery.Inode (walk clearEntry output)
open FsRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m n : Ram} {i j k : Nat} {s bp : Addr}

theorem CheckedBlocks.outside (old : CheckedBlocks m) {a len : Nat}
    (f : RamWriteFrame m n [⟨a,len⟩])
    (sep : a + len ≤ 0x222ae0 ∨ 0x629300 ≤ a) : CheckedBlocks n := by
  apply old.ofAgree
  exact AgreeOn.of_frame f (readsOutside_of_forall fun _ hr =>
    ramfs_free_of_off (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact sep) hr)

theorem CheckedBlocks.saved (old : CheckedBlocks m) (st : Stack s) (bp : Addr) :
    CheckedBlocks (Direct.FsRecovery.Inode.saved m s bp) := by
  have := st.prev
  unfold Stack at st
  exact old.outside (saved_frame st m bp) (.inr (by omega))

theorem CheckedBlocks.header (old : CheckedBlocks m) (hi : i < 256)
    {p : Addr} {bits c : Nat} (v : BitVec bits)
    (atField : p.toNat = (inodeAddr i).toNat + c)
    (inside : c + bits/8 ≤ 104) (away : c + bits/8 ≤ 8 ∨ 16 ≤ c) :
    CheckedBlocks (memStore m p v) := by
  have := inodeAddr_bounds hi
  apply old.retain
  · intro a l ha hl _
    have := inodeAddr_bounds ha
    have := blkAddr_bounds ha hl
    have offset : (inodeAddr a + 8).toNat = (inodeAddr a).toNat + 8 :=
      fieldAddr_toNat ha (c := 8) (by decide)
    exact ⟨load_store_apart m v (by omega)
      (tables_apart_header hi atField inside a l ha hl) (by omega) (by decide),
      load_store_apart m v (by omega)
        (apart_ino (l := 8) hi ha atField offset (by omega) (by decide) (by omega))
        (by omega) (by decide)⟩
  · intro a l _ _ _ lt used
    have := bitmapAddr_bounds (w := ((inoBlk m a l).toNat-1)/64)
      (by have := pool_size.2.2; omega)
    unfold BlkUsed bitmapWord
    rw [KernelObjects.Ramfs.memLoad_memStore_apart _ _ (by omega) (by omega) (by omega)]
    exact used

theorem CheckedBlocks.unlink (old : CheckedBlocks m) (hi : i < 256) :
    CheckedBlocks (SlotModel.FsRun.Open.Rollback.unlinked m i) :=
  old.header hi (0#32) (SlotModel.FsRun.Open.Rollback.links hi) (by decide) (by decide)

private theorem clearEntryHoles (m : Ram) (hi : i < 256) (hj : j < 2048) (hk : k ≤ j)
    (prev : k < j → inoBlk m i k = 0) : inoBlk (clearEntry m i j) i k = 0 := by
  change inoBlk (if inoBlk m i j = 0 then m
    else memStore (unmark m ((inoBlk m i j).toNat-1)) (blkAddr i j) 0#32) i k = 0
  split
  next zero =>
    rcases Nat.eq_or_lt_of_le hk with same | lt
    · rw [same]; exact zero
    exact prev lt
  next _ =>
    rcases Nat.eq_or_lt_of_le hk with same | lt
    · subst k
      exact memLoad_memStore_same32 _ _ _
    have := inodeAddr_bounds hi
    have := blkAddr_bounds hi hj
    have := blkAddr_bounds hi (show k < 2048 by omega)
    have := blkAddr_apart hi hj (show k < 2048 by omega) (by omega)
    have big : ((inoBlk m i j).toNat-1)/64 < 2^32 := by
      have := (inoBlk m i j).isLt
      omega
    have addr : 0x429300 ≤ (bitmapAddr (((inoBlk m i j).toNat-1)/64)).toNat ∧
        (bitmapAddr (((inoBlk m i j).toNat-1)/64)).toNat + 8 ≤ 2^64 := by
      unfold bitmapAddr
      rw [BitVec.toNat_ofNat]
      omega
    unfold inoBlk at addr
    unfold inoBlk unmark
    rw [KernelObjects.Ramfs.memLoad_memStore_apart _ _ (by omega) (by omega) (by omega),
      KernelObjects.Ramfs.memLoad_memStore_apart _ _ (by omega) (by omega) (by omega)]
    exact prev lt

private theorem walkHoles (m : Ram) (hi : i < 256) (hj : j ≤ 2048)
    (hk : k < j) : inoBlk (walk m i j) i k = 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [walk]
    exact clearEntryHoles _ hi (by omega) (by omega) (fun lt => ih (by omega) lt)

private theorem clearHole (hi : i < 256) (hk : k < 2048) (zero : inoBlk m i k = 0) :
    inoBlk (clearSlot m i) i k = 0 := by
  have := inodeAddr_bounds hi
  have := blkAddr_bounds hi hk
  unfold inoBlk at zero ⊢
  refine Eq.trans ((header_frame hi m).memLoad_eq ?_) zero
  simp only [outside_cons,outside_nil]
  omega

theorem CheckedBlocks.release (old : CheckedBlocks m) (hi : i < 256) (st : Stack s)
    (effect : Effects poolWords i m s bp n) (out : n = output m s bp i) :
    CheckedBlocks n := by
  by_cases ready : Ready (Direct.FsRecovery.Inode.saved m s bp) i
  · refine old.clear hi (effect.release ready) ?_ (releaseSplit effect hi st out).2
    intro k hk
    rw [out]
    simp only [output,ite_eq_left ready]
    exact clearHole hi hk (walkHoles (Direct.FsRecovery.Inode.saved m s bp) hi (Nat.le_refl 2048) hk)
  rw [effect.intact ready]
  exact old.saved st bp

theorem CheckedBlocks.freed (old : CheckedBlocks m) (hi : i < 256)
    (freed : Freed poolWords i 2048 m n)
    (bits : ReleasedBits poolWords m (clearSlot n i) i) :
    CheckedBlocks (clearSlot n i) := by
  apply old.clear hi bits (fun k hk => clearHole hi hk (freed.blk _ hk))
  intro a ne ha
  apply Fields.of_slot ha
  intro p hp
  have := inodeAddr_bounds ha
  have := inodeAddr_apart ha hi ne
  unfold Window at hp
  apply (freed.clear_frame hi).outside
  simp only [outside_cons,outside_nil,blkBitmapRegion]
  omega

theorem CheckedBlocks.scan (old : CheckedBlocks m) (hi : i < 256)
    (scan : Scan poolWords m i 2048 m n) : CheckedBlocks (clearSlot n i) :=
  old.freed hi scan.toFreed (scan.finish (by decide) hi (header_frame hi n))

theorem CheckedBlocks.truncate (old : CheckedBlocks m) (hi : i < 256)
    (tr : SlotModel.FsRun.Open.Truncate.Effects poolWords i m bp n) : CheckedBlocks n := by
  apply old.clear hi tr.bits tr.holes
  intro a ne ha
  apply Fields.of_slot ha
  intro p hp
  have := inodeAddr_bounds ha
  have := inodeAddr_apart ha hi ne
  unfold Window at hp
  apply ((saved_frame SlotModel.FsRun.Open.Truncate.stack m bp).trans_append tr.writes).outside
  simp only [outside_append,SlotModel.FsRun.Open.Truncate.changes,outside_cons,outside_nil,
    blkBitmapRegion,SlotModel.FsRun.Open.Truncate.top,BitVec.reduceSub,BitVec.reduceToNat]
  omega

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
