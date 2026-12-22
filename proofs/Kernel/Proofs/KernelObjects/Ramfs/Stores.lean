import Kernel.Proofs.KernelObjects.Ramfs.Invariants

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Kernel.Proofs.KernelObjects.Ramfs

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open X86Proofs.Refine Prelude Kernel.Proofs.SymbolRegions

def Apart (a : Word) (n : Nat) (b : Word) (l : Nat) : Prop :=
  a.toNat + n ≤ b.toNat ∨ b.toNat + l ≤ a.toNat

structure SecretSafe (a : Word) (n : Nat) : Prop where
  low : a.toNat + n ≤ 2 ^ 64
  root : Apart a n (inodeAddr 0 + 16) 8
  dir_id : Apart a n (inodeAddr 1) 8
  dir : Apart a n (inodeAddr 1 + 16) 16
  dir_name : Apart a n (inodeAddr 1 + 40) 7
  key : Apart a n (inodeAddr 2) 32
  key_name : Apart a n (inodeAddr 2 + 40) 10
  key_table : Apart a n (inodeAddr 2 + 104) 8192
  ofiles : Apart a n (ofileAddr 0) 3072

theorem load_store_apart (m : Ram) {a b : Word} {k n l : Nat} (x : BitVec k)
    (low : a.toNat + k / 8 ≤ 2 ^ 64) (h : Apart a (k / 8) b l) (hb : b.toNat + l ≤ 2 ^ 64)
    (hl : n / 8 ≤ l) : memLoad (memStore m a x) b n = memLoad m b n :=
  memLoad_memStore_apart m x low (by omega) (by unfold Apart at h; omega)

theorem load_store_apart_sub (m : Ram) {a b c : Word} {k n l : Nat} (x : BitVec k)
    (low : a.toNat + k / 8 ≤ 2 ^ 64) (h : Apart a (k / 8) b l) (hb : b.toNat + l ≤ 2 ^ 64)
    (h1 : b.toNat ≤ c.toNat) (h2 : c.toNat + n / 8 ≤ b.toNat + l) :
    memLoad (memStore m a x) c n = memLoad m c n :=
  memLoad_memStore_apart m x low (by omega) (by unfold Apart at h; omega)

theorem ofileAddr_toNat {k : Nat} (hk : k < 128) : (ofileAddr k).toNat = 0x211d60 + 24 * k := by
  unfold ofileAddr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem SecretInv.store_core {nk : Nat} {ksz : Word} {m : Ram} (S : SecretInv nk ksz m)
    {a : Word} {k : Nat} (x : BitVec k) (h : SecretSafe a (k / 8))
    (hexcl : ∀ i j, i < 256 → i ≠ 2 → j < 2048 →
      inoBlk (memStore m a x) i j = 0 ∨ nk < (inoBlk (memStore m a x) i j).toNat)
    (hused : ∀ b, b < nk → BlkUsed (memStore m a x) b) :
    SecretInv nk ksz (memStore m a x) := by
  have b0 := inodeAddr_toNat (i := 0) (by decide)
  have b1 := inodeAddr_toNat (i := 1) (by decide)
  have b2 := inodeAddr_toNat (i := 2) (by decide)
  have e0 : ∀ (c n : Nat), 16 ≤ c → c + n / 8 ≤ 24 →
      memLoad (memStore m a x) (inodeAddr 0 + BitVec.ofNat 64 c) n =
        memLoad m (inodeAddr 0 + BitVec.ofNat 64 c) n := fun c n h1 h2 =>
    load_store_apart_sub m x h.low h.root (by bv_omega) (by bv_omega) (by bv_omega)
  have e1 : ∀ (c n : Nat), 16 ≤ c → c + n / 8 ≤ 32 →
      memLoad (memStore m a x) (inodeAddr 1 + BitVec.ofNat 64 c) n =
        memLoad m (inodeAddr 1 + BitVec.ofNat 64 c) n := fun c n h1 h2 =>
    load_store_apart_sub m x h.low h.dir (by bv_omega) (by bv_omega) (by bv_omega)
  have e2 : ∀ (c n : Nat), c + n / 8 ≤ 32 →
      memLoad (memStore m a x) (inodeAddr 2 + BitVec.ofNat 64 c) n =
        memLoad m (inodeAddr 2 + BitVec.ofNat 64 c) n := fun c n h2 =>
    load_store_apart_sub m x h.low h.key (by bv_omega) (by bv_omega) (by bv_omega)
  have z : ∀ i, inodeAddr i + BitVec.ofNat 64 0 = inodeAddr i := fun i => by bv_kernel
  exact
    { key_blocks := S.key_blocks
      root_uid := (e0 20 32 (by decide) (by decide)).trans S.root_uid
      root_mode := (e0 16 32 (by decide) (by decide)).trans S.root_mode
      dir_id := (load_store_apart m x h.low h.dir_id (by bv_omega) (by decide)).trans S.dir_id
      dir_uid := (e1 20 32 (by decide) (by decide)).trans S.dir_uid
      dir_mode := (e1 16 32 (by decide) (by decide)).trans S.dir_mode
      dir_parent := (e1 24 32 (by decide) (by decide)).trans S.dir_parent
      dir_nlink := (e1 28 32 (by decide) (by decide)).trans S.dir_nlink
      dir_name := (load_store_apart m x h.low h.dir_name (by bv_omega) (by decide)).trans S.dir_name
      key_id := ((z 2 ▸ e2 0 64 (by decide) :)).trans S.key_id
      key_uid := (e2 20 32 (by decide)).trans S.key_uid
      key_mode := (e2 16 32 (by decide)).trans S.key_mode
      key_parent := (e2 24 32 (by decide)).trans S.key_parent
      key_nlink := (e2 28 32 (by decide)).trans S.key_nlink
      key_size := (e2 8 64 (by decide)).trans S.key_size
      key_name := (load_store_apart m x h.low h.key_name (by bv_omega) (by decide)).trans S.key_name
      key_blk := fun j hj => by
        have hb := blkAddr_bounds (i := 2) (by decide) hj
        exact (load_store_apart_sub m x h.low h.key_table (by bv_omega) (by bv_omega)
          (by bv_omega)).trans (S.key_blk j hj)
      key_used := hused
      excl := hexcl
      no_fd := fun k hk => by
        have hw := ofileAddr_bounds hk
        have h0 := ofileAddr_toNat (k := 0) (by decide)
        have := S.no_fd k hk
        unfold ofKind ofObj at this ⊢
        rwa [load_store_apart_sub m x h.low h.ofiles (by omega) (by bv_omega) (by bv_omega),
          load_store_apart_sub m x h.low h.ofiles (by omega) (by bv_omega) (by bv_omega)] }

theorem SecretInv.store_safe {nk : Nat} {ksz : Word} {m : Ram} (S : SecretInv nk ksz m)
    {a : Word} {k : Nat} (x : BitVec k) (h : SecretSafe a (k / 8))
    (htab : ∀ i j, i < 256 → j < 2048 → Apart a (k / 8) (blkAddr i j) 4)
    (hbm : Apart a (k / 8) (bitmapAddr 0) 256) : SecretInv nk ksz (memStore m a x) := by
  have eb : ∀ i j, i < 256 → j < 2048 → inoBlk (memStore m a x) i j = inoBlk m i j :=
    fun i j hi hj => by
      have := blkAddr_toNat hi hj
      exact load_store_apart m x h.low (htab i j hi hj) (by omega) (by decide)
  refine S.store_core x h (fun i j hi hne hj => ?_) (fun b hb => ?_)
  · rw [eb i j hi hj]
    exact S.excl i j hi hne hj
  · have hk := S.key_blocks
    have hw := bitmapAddr_toNat (w := b / 64) (by omega)
    have h0 := bitmapAddr_toNat (w := 0) (by decide)
    have := S.key_used b hb
    unfold BlkUsed bitmapWord at this ⊢
    rwa [load_store_apart_sub m x h.low hbm (by omega) (by omega) (by omega)]

structure RamfsSafe (a : Word) (n : Nat) : Prop where
  low : a.toNat + n ≤ 2 ^ 64
  size : ∀ i, i < 256 → Apart a n (inodeAddr i + 8) 8
  parent : ∀ i, i < 256 → Apart a n (inodeAddr i + 24) 4
  hint : Apart a n 0x4292e8 8

theorem RamfsInv.store_core {words : Nat} {m : Ram} (I : RamfsInv words m) {a : Word} {k : Nat}
    (x : BitVec k) (h : RamfsSafe a (k / 8))
    (hblk : ∀ i j, i < 256 → j < 2048 → (inoBlk (memStore m a x) i j).toNat ≤ 64 * words) :
    RamfsInv words (memStore m a x) where
  parent i hi := by
    have hb := inodeAddr_bounds hi
    have : inoParent (memStore m a x) i = inoParent m i :=
      load_store_apart m x h.low (h.parent i hi) (by bv_omega) (by decide)
    rw [this]
    exact I.parent i hi
  size i hi := by
    have hb := inodeAddr_bounds hi
    have : inoSize (memStore m a x) i = inoSize m i :=
      load_store_apart m x h.low (h.size i hi) (by bv_omega) (by decide)
    rw [this]
    exact I.size i hi
  blk := hblk
  hint := by
    have : blkHint (memStore m a x) = blkHint m :=
      load_store_apart m x h.low h.hint (by decide) (by decide)
    rw [this]
    exact I.hint

theorem RamfsInv.store_safe {words : Nat} {m : Ram} (I : RamfsInv words m) {a : Word} {k : Nat}
    (x : BitVec k) (h : RamfsSafe a (k / 8))
    (htab : ∀ i j, i < 256 → j < 2048 → Apart a (k / 8) (blkAddr i j) 4) :
    RamfsInv words (memStore m a x) := by
  refine I.store_core x h (fun i j hi hj => ?_)
  have := blkAddr_toNat hi hj
  have e : inoBlk (memStore m a x) i j = inoBlk m i j :=
    load_store_apart m x h.low (htab i j hi hj) (by omega) (by decide)
  rw [e]
  exact I.blk i j hi hj

theorem apart_ino {i i' : Nat} (hi : i < 256) (hi' : i' < 256) {a b : Word} {n l c c' : Nat}
    (ha : a.toNat = (inodeAddr i).toNat + c) (hb : b.toNat = (inodeAddr i').toNat + c')
    (hc : c + n ≤ 8296) (hc' : c' + l ≤ 8296) (h : i ≠ i' ∨ c + n ≤ c' ∨ c' + l ≤ c) :
    Apart a n b l := by
  unfold Apart
  rw [ha, hb, inodeAddr_toNat hi, inodeAddr_toNat hi']
  omega

theorem fieldAddr_toNat {i : Nat} (hi : i < 256) {c : Nat} (hc : c ≤ 8296) :
    (inodeAddr i + BitVec.ofNat 64 c).toNat = (inodeAddr i).toNat + c := by
  have := inodeAddr_bounds hi
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := c) (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem blkAddr_toNat' {i j : Nat} (hi : i < 256) (hj : j < 2048) :
    (blkAddr i j).toNat = (inodeAddr i).toNat + (104 + 4 * j) := by
  rw [blkAddr_toNat hi hj, inodeAddr_toNat hi]
  omega

theorem tables_apart_header {i : Nat} (hi : i < 256) {a : Word} {n c : Nat}
    (ha : a.toNat = (inodeAddr i).toNat + c) (hc : c + n ≤ 104) :
    ∀ i' j, i' < 256 → j < 2048 → Apart a n (blkAddr i' j) 4 := fun i' j hi' hj =>
  apart_ino (l := 4) hi hi' ha (blkAddr_toNat' hi' hj) (by omega) (by omega) (by omega)

theorem tables_apart_outside {a : Word} {n : Nat}
    (h : a.toNat + n ≤ 0x222ae0 ∨ 0x4292e0 ≤ a.toNat) :
    ∀ i j, i < 256 → j < 2048 → Apart a n (blkAddr i j) 4 := fun i j hi hj => by
  have := blkAddr_bounds hi hj
  have := inodeAddr_bounds hi
  unfold Apart
  omega

theorem secretSafe_outside {a : Word} {n : Nat} (low : a.toNat + n ≤ 2 ^ 64)
    (h : a.toNat + n ≤ 0x211d60 ∨ (0x212960 ≤ a.toNat ∧ a.toNat + n ≤ 0x222ae0) ∨
      0x4292e0 ≤ a.toNat) : SecretSafe a n := by
  have b0 := inodeAddr_toNat (i := 0) (by decide)
  have b1 := inodeAddr_toNat (i := 1) (by decide)
  have b2 := inodeAddr_toNat (i := 2) (by decide)
  have o0 := ofileAddr_toNat (k := 0) (by decide)
  refine ⟨low, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold Apart <;> bv_omega

theorem secretSafe_inode {i : Nat} (hi3 : 3 ≤ i) (hi : i < 256) {a : Word} {n c : Nat}
    (ha : a.toNat = (inodeAddr i).toNat + c) (hc : c + n ≤ 8296) : SecretSafe a n := by
  have bi := inodeAddr_toNat hi
  have b0 := inodeAddr_toNat (i := 0) (by decide)
  have b1 := inodeAddr_toNat (i := 1) (by decide)
  have b2 := inodeAddr_toNat (i := 2) (by decide)
  have o0 := ofileAddr_toNat (k := 0) (by decide)
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold Apart <;> bv_omega

theorem secretSafe_unread {i : Nat} (hi : i < 256) {a : Word} {n c : Nat}
    (ha : a.toNat = (inodeAddr i).toNat + c) (hc : c + n ≤ 8296)
    (h : (32 ≤ c ∧ c + n ≤ 36) ∨ (i ≠ 2 ∧ ((8 ≤ c ∧ c + n ≤ 16) ∨ 104 ≤ c))) :
    SecretSafe a n := by
  by_cases h3 : 3 ≤ i
  · exact secretSafe_inode h3 hi ha hc
  have bi := inodeAddr_toNat hi
  have b0 := inodeAddr_toNat (i := 0) (by decide)
  have b1 := inodeAddr_toNat (i := 1) (by decide)
  have b2 := inodeAddr_toNat (i := 2) (by decide)
  have o0 := ofileAddr_toNat (k := 0) (by decide)
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;>
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold Apart <;> bv_omega

theorem SecretInv.store_blk {nk : Nat} {ksz : Word} {m : Ram} (S : SecretInv nk ksz m)
    {i j : Nat} (hi : i < 256) (hne : i ≠ 2) (hj : j < 2048) (x : BitVec 32)
    (hx : x = 0 ∨ nk < x.toNat) : SecretInv nk ksz (memStore m (blkAddr i j) x) := by
  have ha := blkAddr_toNat' hi hj
  have bi := inodeAddr_bounds hi
  refine S.store_core x (secretSafe_unread hi ha (by omega) (.inr ⟨hne, .inr (by omega)⟩))
    (fun i' j' hi' hne' hj' => ?_) (fun b hb => ?_)
  · by_cases h : i' = i ∧ j' = j
    · obtain ⟨rfl, rfl⟩ := h
      have : inoBlk (memStore m (blkAddr i' j') x) i' j' = x := memLoad_memStore_same32 _ _ _
      rw [this]
      exact hx
    · have : inoBlk (memStore m (blkAddr i j) x) i' j' = inoBlk m i' j' :=
        load_store_apart m x (by omega)
          (apart_ino (l := 4) hi hi' ha (blkAddr_toNat' hi' hj') (by omega) (by omega) (by omega))
          (by have := blkAddr_bounds hi' hj'; have := inodeAddr_bounds hi'; omega) (by decide)
      rw [this]
      exact S.excl i' j' hi' hne' hj'
  · have hk := S.key_blocks
    have hw := bitmapAddr_bounds (w := b / 64) (by omega)
    have := S.key_used b hb
    unfold BlkUsed bitmapWord at this ⊢
    rwa [memLoad_memStore_apart m x (by omega) (by omega) (by omega)]

theorem SecretInv.store_bitmap {nk : Nat} {ksz : Word} {m : Ram} (S : SecretInv nk ksz m)
    {w : Nat} (hw : w < 0x40000) (y : Word)
    (hy : ∀ b, b < nk → b / 64 = w → y.getLsbD (b % 64) = true) :
    SecretInv nk ksz (memStore m (bitmapAddr w) y) := by
  have bw := bitmapAddr_bounds hw
  refine S.store_core y (secretSafe_outside (by omega) (.inr (.inr (by omega))))
    (fun i j hi hne hj => ?_) (fun b hb => ?_)
  · have : inoBlk (memStore m (bitmapAddr w) y) i j = inoBlk m i j :=
      load_store_apart m y (by omega) (tables_apart_outside (.inr (by omega)) i j hi hj)
        (by have := blkAddr_bounds hi hj; have := inodeAddr_bounds hi; omega) (by decide)
    rw [this]
    exact S.excl i j hi hne hj
  · have hk := S.key_blocks
    unfold BlkUsed bitmapWord
    by_cases h : b / 64 = w
    · rw [h, memLoad_memStore_same64]
      exact hy b hb h
    · have ap := bitmapAddr_apart hw (w' := b / 64) (by omega) (fun e => h e.symm)
      have bb := bitmapAddr_bounds (w := b / 64) (by omega)
      rw [memLoad_memStore_apart m y (by omega) (by omega) (by omega)]
      exact S.key_used b hb

theorem ramfsSafe_outside {a : Word} {n : Nat} (low : a.toNat + n ≤ 2 ^ 64)
    (h : a.toNat + n ≤ 0x222ae0 ∨ (0x4292e0 ≤ a.toNat ∧ a.toNat + n ≤ 0x4292e8) ∨
      0x4292f0 ≤ a.toNat) : RamfsSafe a n := by
  refine ⟨low, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · have := inodeAddr_bounds hi
    unfold Apart
    bv_omega
  · have := inodeAddr_bounds hi
    unfold Apart
    bv_omega
  · unfold Apart
    have : (0x4292e8 : Word).toNat = 0x4292e8 := by decide
    omega

theorem ramfsSafe_inode {i : Nat} (hi : i < 256) {a : Word} {n c : Nat}
    (ha : a.toNat = (inodeAddr i).toNat + c) (hc : c + n ≤ 8296)
    (h : c + n ≤ 8 ∨ (16 ≤ c ∧ c + n ≤ 24) ∨ 28 ≤ c) : RamfsSafe a n := by
  have bi := inodeAddr_bounds hi
  refine ⟨by omega, fun i' hi' => ?_, fun i' hi' => ?_, ?_⟩
  · exact apart_ino hi hi' ha (fieldAddr_toNat hi' (c := 8) (by decide)) hc (by decide) (by omega)
  · exact apart_ino hi hi' ha (fieldAddr_toNat hi' (c := 24) (by decide)) hc (by decide)
      (by omega)
  · unfold Apart
    have : (0x4292e8 : Word).toNat = 0x4292e8 := by decide
    omega

theorem RamfsInv.store_blk {words : Nat} {m : Ram} (I : RamfsInv words m) {i j : Nat}
    (hi : i < 256) (hj : j < 2048) (x : BitVec 32) (hx : x.toNat ≤ 64 * words) :
    RamfsInv words (memStore m (blkAddr i j) x) := by
  have ha := blkAddr_toNat' hi hj
  refine I.store_core x (ramfsSafe_inode hi ha (by omega) (.inr (.inr (by omega))))
    (fun i' j' hi' hj' => ?_)
  by_cases h : i' = i ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := h
    have : inoBlk (memStore m (blkAddr i' j') x) i' j' = x := memLoad_memStore_same32 _ _ _
    rw [this]
    exact hx
  · have : inoBlk (memStore m (blkAddr i j) x) i' j' = inoBlk m i' j' :=
      load_store_apart m x (by have := inodeAddr_bounds hi; omega)
        (apart_ino (l := 4) hi hi' ha (blkAddr_toNat' hi' hj') (by omega) (by omega) (by omega))
        (by have := blkAddr_bounds hi' hj'; have := inodeAddr_bounds hi'; omega) (by decide)
    rw [this]
    exact I.blk i' j' hi' hj'

theorem RamfsInv.store_size {words : Nat} {m : Ram} (I : RamfsInv words m) {i : Nat}
    (hi : i < 256) (x : Word) (hx : x.toNat ≤ 0x800000) :
    RamfsInv words (memStore m (inodeAddr i + 8) x) := by
  have ha := fieldAddr_toNat hi (c := 8) (by decide)
  have bi := inodeAddr_bounds hi
  have low : (inodeAddr i + 8).toNat + 64 / 8 ≤ 2 ^ 64 := by
    rw [show (inodeAddr i + 8 : Word) = inodeAddr i + BitVec.ofNat 64 8 from rfl, ha]; omega
  refine ⟨fun i' hi' => ?_, fun i' hi' => ?_, fun i' j' hi' hj' => ?_, ?_⟩
  · have : inoParent (memStore m (inodeAddr i + 8) x) i' = inoParent m i' :=
      load_store_apart m x low
        (apart_ino (l := 4) hi hi' ha (fieldAddr_toNat hi' (c := 24) (by decide)) (by decide)
          (by decide) (by omega))
        (by have := inodeAddr_bounds hi'; have := fieldAddr_toNat hi' (c := 24) (by decide)
            show (inodeAddr i' + BitVec.ofNat 64 24).toNat + 4 ≤ _; omega) (by decide)
    rw [this]
    exact I.parent i' hi'
  · by_cases h : i' = i
    · subst h
      have : inoSize (memStore m (inodeAddr i' + 8) x) i' = x := memLoad_memStore_same64 _ _ _
      rw [this]
      exact hx
    · have : inoSize (memStore m (inodeAddr i + 8) x) i' = inoSize m i' :=
        load_store_apart m x low
          (apart_ino (l := 8) hi hi' ha (fieldAddr_toNat hi' (c := 8) (by decide)) (by decide)
            (by decide) (.inl (fun e => h e.symm)))
          (by have := inodeAddr_bounds hi'; have := fieldAddr_toNat hi' (c := 8) (by decide)
              show (inodeAddr i' + BitVec.ofNat 64 8).toNat + 8 ≤ _; omega) (by decide)
      rw [this]
      exact I.size i' hi'
  · have : inoBlk (memStore m (inodeAddr i + 8) x) i' j' = inoBlk m i' j' :=
      load_store_apart m x low
        (apart_ino (l := 4) hi hi' ha (blkAddr_toNat' hi' hj') (by decide) (by omega) (by omega))
        (by have := blkAddr_bounds hi' hj'; have := inodeAddr_bounds hi'; omega) (by decide)
    rw [this]
    exact I.blk i' j' hi' hj'
  · have : blkHint (memStore m (inodeAddr i + 8) x) = blkHint m :=
      memLoad_memStore_apart m x low (by decide) (by
        have : (0x4292e8 : Word).toNat = 0x4292e8 := by decide
        rw [show (inodeAddr i + 8 : Word) = inodeAddr i + BitVec.ofNat 64 8 from rfl, ha]
        omega)
    rw [this]
    exact I.hint

theorem RamfsInv.store_hdr {words : Nat} {m : Ram} (I : RamfsInv words m) {i : Nat} (hi : i < 256)
    {a : Word} {k c : Nat} (x : BitVec k) (ha : a.toNat = (inodeAddr i).toNat + c)
    (hc : c + k / 8 ≤ 104) (h : c + k / 8 ≤ 8 ∨ (16 ≤ c ∧ c + k / 8 ≤ 24) ∨ 28 ≤ c) :
    RamfsInv words (memStore m a x) :=
  I.store_safe x (ramfsSafe_inode hi ha (by omega) h) (tables_apart_header hi ha hc)

theorem SecretInv.store_hdr {nk : Nat} {ksz : Word} {m : Ram} (S : SecretInv nk ksz m) {i : Nat}
    (hi : i < 256) {a : Word} {k c : Nat} (x : BitVec k) (ha : a.toNat = (inodeAddr i).toNat + c)
    (hc : c + k / 8 ≤ 104)
    (h : 3 ≤ i ∨ (32 ≤ c ∧ c + k / 8 ≤ 36) ∨ (i ≠ 2 ∧ 8 ≤ c ∧ c + k / 8 ≤ 16)) :
    SecretInv nk ksz (memStore m a x) := by
  have b0 := bitmapAddr_toNat (w := 0) (by decide)
  have bi := inodeAddr_bounds hi
  refine S.store_safe x ?_ (tables_apart_header hi ha hc) (by unfold Apart; omega)
  rcases h with h | h | h
  · exact secretSafe_inode h hi ha (by omega)
  · exact secretSafe_unread hi ha (by omega) (.inl h)
  · exact secretSafe_unread hi ha (by omega) (.inr ⟨h.1, .inl h.2⟩)

theorem RamfsInv.store_parent {words : Nat} {m : Ram} (I : RamfsInv words m) {i : Nat}
    (hi : i < 256) (x : BitVec 32) (hx : x.toNat < 256) :
    RamfsInv words (memStore m (inodeAddr i + 24) x) := by
  have ha := fieldAddr_toNat hi (c := 24) (by decide)
  have bi := inodeAddr_bounds hi
  have low : (inodeAddr i + 24).toNat + 32 / 8 ≤ 2 ^ 64 := by
    rw [show (inodeAddr i + 24 : Word) = inodeAddr i + BitVec.ofNat 64 24 from rfl, ha]; omega
  refine ⟨fun i' hi' => ?_, fun i' hi' => ?_, fun i' j' hi' hj' => ?_, ?_⟩
  · by_cases h : i' = i
    · subst h
      have : inoParent (memStore m (inodeAddr i' + 24) x) i' = x := memLoad_memStore_same32 _ _ _
      rw [this]
      exact hx
    · have : inoParent (memStore m (inodeAddr i + 24) x) i' = inoParent m i' :=
        load_store_apart m x low
          (apart_ino (l := 4) hi hi' ha (fieldAddr_toNat hi' (c := 24) (by decide)) (by decide)
            (by decide) (.inl (fun e => h e.symm)))
          (by have := inodeAddr_bounds hi'; have := fieldAddr_toNat hi' (c := 24) (by decide)
              show (inodeAddr i' + BitVec.ofNat 64 24).toNat + 4 ≤ _; omega) (by decide)
      rw [this]
      exact I.parent i' hi'
  · have : inoSize (memStore m (inodeAddr i + 24) x) i' = inoSize m i' :=
      load_store_apart m x low
        (apart_ino (l := 8) hi hi' ha (fieldAddr_toNat hi' (c := 8) (by decide)) (by decide)
          (by decide) (by omega))
        (by have := inodeAddr_bounds hi'; have := fieldAddr_toNat hi' (c := 8) (by decide)
            show (inodeAddr i' + BitVec.ofNat 64 8).toNat + 8 ≤ _; omega) (by decide)
    rw [this]
    exact I.size i' hi'
  · have : inoBlk (memStore m (inodeAddr i + 24) x) i' j' = inoBlk m i' j' :=
      load_store_apart m x low
        (apart_ino (l := 4) hi hi' ha (blkAddr_toNat' hi' hj') (by decide) (by omega) (by omega))
        (by have := blkAddr_bounds hi' hj'; have := inodeAddr_bounds hi'; omega) (by decide)
    rw [this]
    exact I.blk i' j' hi' hj'
  · have : blkHint (memStore m (inodeAddr i + 24) x) = blkHint m :=
      memLoad_memStore_apart m x low (by decide) (by
        have : (0x4292e8 : Word).toNat = 0x4292e8 := by decide
        rw [show (inodeAddr i + 24 : Word) = inodeAddr i + BitVec.ofNat 64 24 from rfl, ha]
        omega)
    rw [this]
    exact I.hint

theorem memStore_zero_split (m : Ram) (a : Word) :
    memStore m a (0#64) = memStore (memStore m a (0#32)) (a + 4) (0#32) := by
  simp [memStore, List.range_succ, BitVec.add_assoc]

theorem RamfsInv.store_detach {words : Nat} {m : Ram} (I : RamfsInv words m) {i : Nat}
    (hi : i < 256) : RamfsInv words (memStore m (inodeAddr i + 24) (0#64)) := by
  rw [memStore_zero_split, BitVec.add_assoc]
  exact (I.store_parent hi (0#32) (by decide)).store_hdr hi (0#32)
    (fieldAddr_toNat hi (c := 28) (by decide)) (by decide) (by decide)

theorem RamfsInv.store_high {words : Nat} {m : Ram} (I : RamfsInv words m) {a : Word} {k : Nat}
    (x : BitVec k) (low : a.toNat + k / 8 ≤ 2 ^ 64) (h : 0x629300 ≤ a.toNat) :
    RamfsInv words (memStore m a x) :=
  I.store_safe x (ramfsSafe_outside low (.inr (.inr (by omega))))
    (tables_apart_outside (.inr (by omega)))

theorem SecretInv.store_high {nk : Nat} {ksz : Word} {m : Ram} (S : SecretInv nk ksz m) {a : Word}
    {k : Nat} (x : BitVec k) (low : a.toNat + k / 8 ≤ 2 ^ 64) (h : 0x629300 ≤ a.toNat) :
    SecretInv nk ksz (memStore m a x) := by
  have b0 := bitmapAddr_toNat (w := 0) (by decide)
  exact S.store_safe x (secretSafe_outside low (.inr (.inr (by omega))))
    (tables_apart_outside (.inr (by omega))) (by unfold Apart; omega)

theorem RamfsInv.store_low {words : Nat} {m : Ram} (I : RamfsInv words m) {a : Word} {k : Nat}
    (x : BitVec k) (h : a.toNat + k / 8 ≤ 0x211d60) : RamfsInv words (memStore m a x) :=
  I.store_safe x (ramfsSafe_outside (by omega) (.inl (by omega)))
    (tables_apart_outside (.inl (by omega)))

theorem SecretInv.store_low {nk : Nat} {ksz : Word} {m : Ram} (S : SecretInv nk ksz m) {a : Word}
    {k : Nat} (x : BitVec k) (h : a.toNat + k / 8 ≤ 0x211d60) :
    SecretInv nk ksz (memStore m a x) := by
  have b0 := bitmapAddr_toNat (w := 0) (by decide)
  exact S.store_safe x (secretSafe_outside (by omega) (.inl h))
    (tables_apart_outside (.inl (by omega))) (by unfold Apart; omega)

end Kernel.Proofs.KernelObjects.Ramfs
