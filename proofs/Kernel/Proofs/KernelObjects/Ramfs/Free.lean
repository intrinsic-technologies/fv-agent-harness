import Kernel.Proofs.KernelObjects.Ramfs.Addresses
import Kernel.Proofs.KernelObjects.Ramfs.Stores

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Kernel.Proofs.KernelObjects.Ramfs

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open X86Proofs.Refine Prelude Kernel.Proofs.SymbolRegions

structure Freed (words i j : Nat) (m mj : Ram) : Prop where
  frame : RamWriteFrame m mj [⟨(inodeAddr i).toNat + 104, 8192⟩, blkBitmapRegion]
  inv : RamfsInv words mj
  secret : ∀ nk ksz, i ≠ 2 → SecretInv nk ksz m → SecretInv nk ksz mj
  blk : ∀ j', j' < j → inoBlk mj i j' = 0

theorem Freed.init {words i : Nat} {m : Ram} (I : RamfsInv words m) : Freed words i 0 m m :=
  ⟨.refl _ _, I, fun _ _ _ S => S, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem Freed.skip {words i j : Nat} {m mj : Ram} (F : Freed words i j m mj)
    (hx : inoBlk mj i j = 0) : Freed words i (j + 1) m mj :=
  ⟨F.frame, F.inv, F.secret, fun j' h => if e : j' = j then e ▸ hx else F.blk j' (by omega)⟩

theorem Freed.step {words i j : Nat} {m mj : Ram} (hw : words ≤ 0x40000) (hi : i < 256)
    (hj : j < 2048) (F : Freed words i j m mj) (hx : inoBlk mj i j ≠ 0) :
    Freed words i (j + 1) m
      (memStore (memStore mj (bitmapAddr (((inoBlk mj i j).toNat - 1) / 64))
          (bitmapWord mj (((inoBlk mj i j).toNat - 1) / 64) &&&
            clearMask (((inoBlk mj i j).toNat - 1) % 64)))
        (blkAddr i j) (0 : BitVec 32)) := by
  have hxw := F.inv.blk i j hi hj
  have hex := fun nk ksz hne S => (F.secret nk ksz hne S).excl i j hi hne hj
  generalize inoBlk mj i j = x at hx hxw hex ⊢
  have hwd : (x.toNat - 1) / 64 < 0x40000 := by omega
  have bw := bitmapAddr_bounds hwd
  have ha := blkAddr_toNat' hi hj
  have bi := inodeAddr_bounds hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (F.frame.memStore _ ?_).memStore _ ?_
    · exact inRegions_tail (inRegions_head (by simp only [blkBitmapRegion]; omega))
    · exact inRegions_head (by dsimp only; omega)
  · exact (F.inv.store_safe _ (ramfsSafe_outside (by omega) (.inr (.inr (by omega))))
      (tables_apart_outside (.inr (by omega)))).store_blk hi hj 0 (by simp)
  · intro nk ksz hne S
    have S' := F.secret nk ksz hne S
    refine (S'.store_bitmap hwd _ ?_).store_blk hi hne hj 0 (.inl rfl)
    intro b hb hbw
    have hused := S'.key_used b hb
    unfold BlkUsed at hused
    rw [hbw] at hused
    have hnk : nk < x.toNat := (hex nk ksz hne S).resolve_left hx
    rw [BitVec.getLsbD_and, hused, Bool.true_and]
    exact clearMask_getLsbD (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by omega)
  · intro j' hj'
    by_cases e : j' = j
    · subst e
      exact memLoad_memStore_same32 _ _ _
    · have h0 := F.blk j' (by omega)
      have ap := blkAddr_apart hi (j := j') (by omega) hj e
      have bj := blkAddr_bounds hi (j := j') (by omega)
      unfold inoBlk at h0 ⊢
      rw [memLoad_memStore_apart _ _ (by omega) (by omega) (by omega),
        memLoad_memStore_apart _ _ (by omega) (by omega) (by omega)]
      exact h0

theorem Freed.load {words i j : Nat} {m mj : Ram} (F : Freed words i j m mj)
    {a : Word} {k : Nat} (low : a.toNat + k / 8 ≤ 2 ^ 64)
    (h : (a.toNat + k / 8 ≤ (inodeAddr i).toNat + 104 ∨ (inodeAddr i).toNat + 8296 ≤ a.toNat) ∧
      (a.toNat + k / 8 ≤ 0x429300 ∨ 0x629300 ≤ a.toNat)) :
    memLoad mj a k = memLoad m a k := by
  refine F.frame.memLoad_eq ⟨low, fun r hr => ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl
  · simp only; omega
  · simp only [blkBitmapRegion]; omega

def clearSlot (mf : Ram) (i : Nat) : Ram :=
  memStore (memStore (memStore (memStore mf (inodeAddr i + 8) (0 : Word)) (inodeAddr i) (0 : Word))
    (inodeAddr i + 16) (0 : BitVec 32)) (inodeAddr i + 40) (0 : BitVec 8)

theorem Freed.clear_frame {words i : Nat} {m0 mf : Ram} (hi : i < 256)
    (F : Freed words i 2048 m0 mf) :
    RamWriteFrame m0 (clearSlot mf i) [⟨(inodeAddr i).toNat, 8296⟩, blkBitmapRegion] := by
  have bi := inodeAddr_bounds hi
  have hsz : (inodeAddr i + 8).toNat = (inodeAddr i).toNat + 8 :=
    fieldAddr_toNat hi (c := 8) (by decide)
  have hmd : (inodeAddr i + 16).toNat = (inodeAddr i).toNat + 16 :=
    fieldAddr_toNat hi (c := 16) (by decide)
  have hnm : (inodeAddr i + 40).toNat = (inodeAddr i).toNat + 40 :=
    fieldAddr_toNat hi (c := 40) (by decide)
  refine ((((F.frame.mono (within_cons mem0 (by dsimp only; omega)
    (within_cons mem1 ⟨Nat.le_refl _, Nat.le_refl _⟩ (within_nil _)))).memStore _ ?_).memStore _
    ?_).memStore _ ?_).memStore _ ?_ <;>
  exact inRegions_head (by dsimp only; omega)

theorem Freed.clear_inv {words i : Nat} {m0 mf : Ram} (hi : i < 256)
    (F : Freed words i 2048 m0 mf) : RamfsInv words (clearSlot mf i) :=
  (((F.inv.store_size hi 0 (by decide)).store_hdr hi (0 : Word) (c := 0) rfl (by decide)
    (.inl (by decide))).store_hdr hi (0 : BitVec 32)
    (fieldAddr_toNat hi (c := 16) (by decide)) (by decide)
    (.inr (.inl ⟨by decide, by decide⟩))).store_hdr hi (0 : BitVec 8)
    (fieldAddr_toNat hi (c := 40) (by decide)) (by decide) (.inr (.inr (by decide)))

theorem Freed.clear_secret {words i : Nat} {m0 mf : Ram} (hi : i < 256)
    (F : Freed words i 2048 m0 mf) {nk : Nat} {ksz : Word} (h3 : 3 ≤ i)
    (S : SecretInv nk ksz m0) : SecretInv nk ksz (clearSlot mf i) :=
  ((((F.secret nk ksz (by omega) S).store_hdr hi (0 : Word)
    (fieldAddr_toNat hi (c := 8) (by decide)) (by decide) (.inl h3)).store_hdr hi (0 : Word)
    (c := 0) rfl (by decide) (.inl h3)).store_hdr hi (0 : BitVec 32)
    (fieldAddr_toNat hi (c := 16) (by decide)) (by decide) (.inl h3)).store_hdr hi (0 : BitVec 8)
    (fieldAddr_toNat hi (c := 40) (by decide)) (by decide) (.inl h3)

theorem load_above_slot {m m' : Ram} {i : Nat} (hi : i < 256)
    (f : RamWriteFrame m m' [⟨(inodeAddr i).toNat, 8296⟩, blkBitmapRegion]) {a : Word} {k : Nat}
    (low : a.toNat + k / 8 ≤ 2 ^ 64) (h : 0x629300 ≤ a.toNat) : memLoad m' a k = memLoad m a k := by
  have bi := inodeAddr_bounds hi
  refine f.memLoad_eq ?_
  simp only [outside_cons, outside_nil, blkBitmapRegion]
  omega

end Kernel.Proofs.KernelObjects.Ramfs
