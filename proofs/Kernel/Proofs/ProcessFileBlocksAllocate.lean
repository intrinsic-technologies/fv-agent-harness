import Kernel.Proofs.ProcessFileBlocksWrite

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.Ramfs
open FsRun SlotModel.RamfsWrite SlotModel.ColdGuardWrite
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {m r : Ram} {i k j u b d a l n : Nat} {off : Addr}

private theorem probeBound (fs : RamfsInv poolWords m) (f : FreeAt m u b) :
    probeIdx m u < poolWords :=
  wordIdx_lt (fs.hint.resolve_right (by decide)) f.wordLt

private theorem allocationLoad (fs : RamfsInv poolWords m) (hi : i < 256) (hj : j < 2048)
    (f : FreeAt m u b) {p : Addr} {bits : Nat}
    (lo : p.toNat + bits/8 ≤ 0x4292e0) (sep : KernelObjects.Ramfs.Apart (blkAddr i j) 4 p (bits/8)) :
    memLoad (allocation m i j u b) p bits = memLoad m p bits := by
  have := bitmapAddr_bounds (Nat.lt_trans (probeBound fs f) pool_size.2.2)
  have := inodeAddr_bounds hi
  have := blkAddr_bounds hi hj
  have hint : (0x4292e8 : Addr).toNat = 0x4292e8 := rfl
  unfold allocation publish mark
  rw [load_store_apart _ _ (by omega) sep (by omega) (Nat.le_refl _),
    KernelObjects.Ramfs.memLoad_memStore_apart _ _ (by omega) (by omega) (by omega),
    KernelObjects.Ramfs.memLoad_memStore_apart _ _ (by omega) (by omega) (by omega)]

private theorem allocationOther (fs : RamfsInv poolWords m) (hi : i < 256)
    (hj : j < 2048) (f : FreeAt m u b) (ha : a < 256) (hl : l < 2048)
    (ne : ¬ (a = i ∧ l = j)) :
    inoBlk (allocation m i j u b) a l = inoBlk m a l := by
  have := inodeAddr_bounds ha
  have := blkAddr_bounds ha hl
  exact allocationLoad (p := blkAddr a l) (bits := 32) fs hi hj f (by omega)
    (apart_ino hi ha (blkAddr_toNat' hi hj) (blkAddr_toNat' ha hl)
      (by omega) (by omega) (by omega))

theorem getBlockOther (fs : RamfsInv poolWords m) (hi : i < 256)
    (idx : blockIndex off k < 2048) (pick : GetBlock i off k m r n)
    (ha : a < 256) (hl : l < 2048) (ne : ¬ (a = i ∧ l = blockIndex off k)) :
    inoBlk r a l = inoBlk m a l := by
  cases pick with
  | present => rfl
  | fresh _ f => exact allocationOther fs hi idx f ha hl ne

theorem getBlockSize (fs : RamfsInv poolWords m) (hi : i < 256)
    (idx : blockIndex off k < 2048) (pick : GetBlock i off k m r n) (ha : a < 256) :
    inoSize r a = inoSize m a := by
  cases pick with
  | present => rfl
  | fresh _ f =>
    have := inodeAddr_bounds ha
    have eq : (inodeAddr a + 8).toNat = (inodeAddr a).toNat + 8 :=
      fieldAddr_toNat ha (c := 8) (by decide)
    exact allocationLoad (p := inodeAddr a + 8) (bits := 64) fs hi idx f (by omega)
      (apart_ino hi ha (blkAddr_toNat' hi idx) eq (by omega) (by decide) (by omega))

theorem fsGetBlock (fs : RamfsInv poolWords m) (hi : i < 256)
    (idx : blockIndex off k < 2048) (pick : GetBlock i off k m r n) :
    RamfsInv poolWords r := by
  cases pick with
  | present => exact fs
  | fresh _ f =>
    have bound := probeBound fs f
    have := bitmapAddr_bounds (Nat.lt_trans bound pool_size.2.2)
    have := f.bitLt
    unfold allocation publish mark
    refine RamfsInv.store_blk ?_ hi idx _ ?_
    · apply hint_inv _ bound
      exact fs.store_safe _ (ramfsSafe_outside (by omega) (.inr (.inr (by omega))))
        (tables_apart_outside (.inr (by omega)))
    · rw [blockValue (by omega)]
      omega

theorem freeAtUnused (f : FreeAt m u b) : ¬ BlkUsed m (64 * probeIdx m u + b) := by
  have := f.bitLt
  intro used
  unfold BlkUsed at used
  rw [show (64 * probeIdx m u + b) / 64 = probeIdx m u by omega,
      show (64 * probeIdx m u + b) % 64 = b by omega] at used
  exact Bool.false_ne_true (f.clear.symm.trans used)

private theorem allocationUsed (fs : RamfsInv poolWords m) (hi : i < 256)
    (hj : j < 2048) (f : FreeAt m u b) (hd : d < 64 * poolWords)
    (used : d = 64 * probeIdx m u + b ∨ BlkUsed m d) :
    BlkUsed (allocation m i j u b) d := by
  have dw : d / 64 < 0x40000 := by have := pool_size.2.2; omega
  have hw := Nat.lt_trans (probeBound fs f) pool_size.2.2
  have := bitmapAddr_bounds hw
  have := bitmapAddr_bounds dw
  have := inodeAddr_bounds hi
  have := blkAddr_bounds hi hj
  have hb := f.bitLt
  have hint : (0x4292e8 : Addr).toNat = 0x4292e8 := rfl
  unfold BlkUsed bitmapWord allocation publish mark
  rw [KernelObjects.Ramfs.memLoad_memStore_apart _ _ (by omega) (by omega) (by omega),
      KernelObjects.Ramfs.memLoad_memStore_apart _ _ (by omega) (by omega) (by omega)]
  by_cases eq : d / 64 = probeIdx m u
  · rw [eq,memLoad_memStore_same64,BitVec.getLsbD_or]
    rcases used with hit | old
    · have bit : d % 64 = b := by omega
      rw [bit,BitVec.shiftLeft_eq_mul_twoPow,BitVec.one_mul,BitVec.getLsbD_twoPow]
      simp [hb]
    · unfold BlkUsed at old
      rw [eq] at old
      rw [old,Bool.or_true]
  · have := bitmapAddr_apart dw hw eq
    rw [KernelObjects.Ramfs.memLoad_memStore_apart _ _ (by omega) (by omega) (by omega)]
    exact used.resolve_left (by omega)

theorem Owned.unclaimed (old : Owned m) {d : Nat} (unused : ¬ BlkUsed m d)
    (ha : a < 256) (hl : l < 2048) : (inoBlk m a l).toNat ≠ d+1 := by
  intro eq
  have nz : inoBlk m a l ≠ 0 := by
    intro z
    rw [z] at eq
    exact Nat.succ_ne_zero d eq.symm
  have h := old.used a l ha hl nz
  rw [eq,Nat.add_sub_cancel] at h
  exact unused h

private theorem Owned.allocate (old : Owned m) (fs : RamfsInv poolWords m)
    (hi : i < 256) (hj : j < 2048) (f : FreeAt m u b) :
    Owned (allocation m i j u b) := by
  have bound := probeBound fs f
  have := f.bitLt
  have hd : 64 * probeIdx m u + b < 64 * poolWords := by omega
  have entry : (inoBlk (allocation m i j u b) i j).toNat = 64 * probeIdx m u + b + 1 := by
    unfold allocation publish inoBlk
    rw [memLoad_memStore_same32,blockValue hd]
  have unused := freeAtUnused f
  constructor
  · intro a l ha hl nz
    by_cases loc : a = i ∧ l = j
    · obtain ⟨rfl,rfl⟩ := loc
      rw [entry,Nat.add_sub_cancel]
      exact allocationUsed fs ha hl f hd (.inl rfl)
    rw [allocationOther fs hi hj f ha hl loc] at nz ⊢
    have pos : (inoBlk m a l).toNat ≠ 0 := fun h => nz (BitVec.eq_of_toNat_eq h)
    have := fs.blk a l ha hl
    exact allocationUsed fs hi hj f (by omega) (.inr (old.used _ _ ha hl nz))
  · intro a l c p ha hl hc hp nz eq
    by_cases left : a = i ∧ l = j
    · by_cases right : c = i ∧ p = j
      · exact ⟨left.1.trans right.1.symm,left.2.trans right.2.symm⟩
      rw [allocationOther fs hi hj f hc hp right,left.1,left.2] at eq
      exact (old.unclaimed unused hc hp ((congrArg BitVec.toNat eq.symm).trans entry)).elim
    rw [allocationOther fs hi hj f ha hl left] at nz eq
    by_cases right : c = i ∧ p = j
    · rw [right.1,right.2] at eq
      exact (old.unclaimed unused ha hl ((congrArg BitVec.toNat eq).trans entry)).elim
    rw [allocationOther fs hi hj f hc hp right] at eq
    exact old.unique _ _ _ _ ha hl hc hp nz eq

theorem Owned.getBlock (old : Owned m) (fs : RamfsInv poolWords m)
    (hi : i < 256) (idx : blockIndex off k < 2048) (pick : GetBlock i off k m r n) :
    Owned r := by
  cases pick with
  | present => exact old
  | fresh _ f => exact old.allocate fs hi idx f

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
