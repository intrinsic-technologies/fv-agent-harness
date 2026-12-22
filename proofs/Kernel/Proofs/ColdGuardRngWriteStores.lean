import Kernel.Proofs.ColdGuardRngWriteOutside

namespace Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {s a : Addr} {i j k : Nat} {m : Ram}

theorem State.metaStore (h : State w m) (v : BitVec k)
    (lo : 0x222ae0 ≤ a.toNat) (hi : a.toNat+k/8 ≤ 0x629300)
    (work : a.toNat+k/8 ≤ 0x4292f0 ∨ 0x4292f4 ≤ a.toNat)
    (fs : RamfsInv poolWords (memStore m a v))
    (key : Direct.FsRun.Protected w (memStore m a v)) : State w (memStore m a v) := by
  refine ⟨⟨fs,key,?_,?_⟩,?_,Direct.HighCopy.PoolBacked.store h.pool _ _,
    fun p hp => memStore_isSome _ _ _ _ (h.present p hp)⟩
  · unfold WorkIndex
    rw [read_past _ _ _ _ _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega)]
    exact h.boot.work
  · unfold poolBase
    rw [read_past _ _ _ _ _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega)]
    exact h.boot.pool
  · unfold LayoutWord
    rw [read_past _ _ _ _ _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega)]
    exact h.layout

theorem State.size (h : State w m) (hi : i < 256) (ordinary : i ≠ 2)
    (v : Addr) (fits : v.toNat ≤ 0x800000) :
    State w (memStore m (inodeAddr i + 8) v) := by
  have bounds := inodeAddr_bounds hi
  have eq : (inodeAddr i + 8).toNat = (inodeAddr i).toNat+8 :=
    fieldAddr_toNat hi (c := 8) (by decide)
  exact h.metaStore v (by omega) (by omega) (.inl (by omega)) (h.boot.fs.store_size hi v fits)
    (h.boot.key.store_hdr hi v eq (by decide) (.inr (.inr ⟨ordinary,by decide,by decide⟩)))

theorem State.block (h : State w m) (hi : i < 256) (ordinary : i ≠ 2)
    (idx : j < 2048) (v : BitVec 32) (low : keyPages w < v.toNat)
    (high : v.toNat ≤ 64*poolWords) : State w (memStore m (blkAddr i j) v) := by
  have := inodeAddr_bounds hi
  have := blkAddr_bounds hi idx
  exact h.metaStore v (by omega) (by omega) (.inl (by omega))
    (h.boot.fs.store_blk hi idx v high) (h.boot.key.store_blk hi ordinary idx v (.inr low))

theorem State.bitmap (h : State w m) (idx : j < poolWords) (mask : Addr) :
    State w (memStore m (bitmapAddr j) (mask ||| bitmapWord m j)) := by
  have bound := Nat.lt_trans idx pool_size.2.2
  have := bitmapAddr_bounds bound
  refine h.metaStore _ (by omega) (by omega) (.inr (by omega)) ?_ ?_
  · exact h.boot.fs.store_safe _ (ramfsSafe_outside (by omega) (.inr (.inr (by omega))))
      (tables_apart_outside (.inr (by omega)))
  · refine h.boot.key.store_bitmap bound _ ?_
    intro b hb word
    have used := h.boot.key.key_used b hb
    unfold BlkUsed at used
    rw [word] at used
    rw [BitVec.getLsbD_or,used,Bool.or_true]

theorem hint_inv (fs : RamfsInv poolWords m) (idx : j < poolWords) :
    RamfsInv poolWords (memStore m 0x4292e8 (bump j)) := by
  have hint : (0x4292e8 : Addr).toNat = 0x4292e8 := rfl
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun i b hi hb => ?_,.inl ?_⟩
  · have := inodeAddr_bounds hi
    have addr : (inodeAddr i+24).toNat = (inodeAddr i).toNat + 24 :=
      fieldAddr_toNat hi (c := 24) (by decide)
    unfold inoParent
    rw [read_past _ _ _ _ _ (by unfold Separate; omega)]
    exact fs.parent i hi
  · have := inodeAddr_bounds hi
    have addr : (inodeAddr i+8).toNat = (inodeAddr i).toNat + 8 :=
      fieldAddr_toNat hi (c := 8) (by decide)
    unfold inoSize
    rw [read_past _ _ _ _ _ (by unfold Separate; omega)]
    exact fs.size i hi
  · have := inodeAddr_bounds hi
    have := blkAddr_bounds hi hb
    unfold inoBlk
    rw [read_past _ _ _ _ _ (by unfold Separate; omega)]
    exact fs.blk i b hi hb
  · have := pool_size.2.2
    unfold blkHint
    rw [word64_at,bump,addr_nat (by omega)]
    exact idx

theorem State.hint (h : State w m) (idx : j < poolWords) :
    State w (memStore m 0x4292e8 (bump j)) := by
  refine h.metaStore _ (by decide) (by decide) (by decide) (hint_inv h.boot.fs idx) ?_
  exact h.boot.key.store_safe _ (secretSafe_outside (by decide) (.inr (.inr (by decide))))
    (tables_apart_outside (.inr (by decide))) (.inl (by decide))

theorem Changed.size (hi : i < 256) (v : Addr) :
    Changed w s i m (memStore m (inodeAddr i + 8) v) := by
  have := inodeAddr_bounds hi
  have addr : (inodeAddr i+8).toNat = (inodeAddr i).toNat + 8 :=
    fieldAddr_toNat hi (c := 8) (by decide)
  refine ⟨Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_,memStore_isSome _ _ _⟩
  intro p hp l u
  exact hp.2.1 ⟨by omega,by omega⟩

theorem Changed.block (hi : i < 256) (idx : j < 2048) (v : BitVec 32) :
    Changed w s i m (memStore m (blkAddr i j) v) := by
  have := inodeAddr_bounds hi
  have := blkAddr_bounds hi idx
  refine ⟨Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_,memStore_isSome _ _ _⟩
  intro p hp l u
  exact hp.2.2.1 ⟨by omega,by omega⟩

theorem Changed.bitmap (idx : j < poolWords) (v : Addr) :
    Changed w s i m (memStore m (bitmapAddr j) v) := by
  have := bitmapAddr_bounds (Nat.lt_trans idx pool_size.2.2)
  refine ⟨Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_,memStore_isSome _ _ _⟩
  intro p hp l u
  exact hp.2.2.2.2 ⟨by omega,by omega⟩

theorem Changed.hint (v : Addr) : Changed w s i m (memStore m 0x4292e8 v) := by
  refine ⟨Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_,memStore_isSome _ _ _⟩
  exact fun _ hp l u => hp.2.2.2.1 ⟨l,u⟩

end Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
