import Kernel.Proofs.KernelObjects.Ramfs.Free

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Kernel.Proofs.KernelTables.RuntimeInode.Release

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Refine
open Kernel.Proofs.KernelObjects.Ramfs

variable {m n u : Ram} {i j words : Nat}

def Seen (m : Ram) (i j b : Nat) : Prop := ∃ r < j, (inoBlk m i r).toNat = b + 1

theorem seen_next (m : Ram) (i j b : Nat) :
    Seen m i (j+1) b ↔ Seen m i j b ∨ (inoBlk m i j).toNat = b + 1 := by
  constructor
  · rintro ⟨r,hr,e⟩
    by_cases h : r = j
    · subst r; exact .inr e
    · exact .inl ⟨r, by omega, e⟩
  · rintro (⟨r, hr, e⟩ | e)
    · exact ⟨r, by omega, e⟩
    · exact ⟨j, Nat.lt_succ_self _, e⟩

def unmark (m : Ram) (b : Nat) :=
  memStore m (bitmapAddr (b/64)) (bitmapWord m (b/64) &&& clearMask (b%64))

theorem unmark_bit (hw : words ≤ 0x40000) {b d : Nat} (hb : b < 64 * words) (hd : d < 64 * words) :
    BlkUsed (unmark m b) d ↔ BlkUsed m d ∧ b ≠ d := by
  have bw := bitmapAddr_bounds (w := b/64) (by omega)
  have dw := bitmapAddr_bounds (w := d/64) (by omega)
  unfold BlkUsed unmark bitmapWord
  by_cases eq : b/64 = d/64
  · rw [eq, memLoad_memStore_same64, BitVec.getLsbD_and]
    by_cases e : b = d
    · subst d
      have z : (clearMask (b%64)).getLsbD (b%64) = false :=
        (show ∀ t : Fin 64, (clearMask t.val).getLsbD t.val = false by decide +kernel)
          ⟨b%64, by omega⟩
      simp [z]
    · rw [clearMask_getLsbD (by omega) (by omega) (by omega)]
      simp [e]
  · have ap := bitmapAddr_apart (w := b/64) (w' := d/64) (by omega) (by omega) eq
    rw [KernelObjects.Ramfs.memLoad_memStore_apart _ _ (by omega) (by omega) (by omega)]
    simp [show b ≠ d by omega]

structure Scan (words : Nat) (m : Ram) (i j : Nat) (start n : Ram) : Prop extends Freed words i j start n where
  suffix : ∀ r, j ≤ r → r < 2048 → inoBlk n i r = inoBlk m i r
  bits : ∀ b, b < 64 * words → (BlkUsed n b ↔ BlkUsed m b ∧ ¬ Seen m i j b)

variable {start : Ram}

theorem Scan.init (hw : words ≤ 0x40000) (hi : i < 256) (I : RamfsInv words start)
    (a : BitVec 64) (x : BitVec 64) (ha : 0x629300 ≤ a.toNat) (bound : a.toNat + 8 ≤ 2^64)
    (eq : start = memStore m a x) : Scan words m i 0 start start := by
  subst start
  refine ⟨Freed.init I, fun r _ hr => ?_, fun b hb => ?_⟩
  · have bi := inodeAddr_bounds hi
    have br := blkAddr_bounds hi hr
    exact KernelObjects.Ramfs.memLoad_memStore_apart _ _ (by omega) (by omega) (by omega)
  · have bb := bitmapAddr_bounds (w := b/64) (by omega)
    unfold BlkUsed bitmapWord
    rw [KernelObjects.Ramfs.memLoad_memStore_apart _ _ (by omega) (by omega) (by omega)]
    simp [Seen]

theorem Scan.skip (s : Scan words m i j start n) (hj : j < 2048) (zero : inoBlk n i j = 0) :
    Scan words m i (j+1) start n := by
  refine ⟨s.toFreed.skip zero, fun r hr => s.suffix r (by omega), fun b hb => ?_⟩
  rw [s.bits b hb, seen_next, ← s.suffix j (Nat.le_refl _) hj, zero]
  simp

theorem Scan.step (hw : words ≤ 0x40000) (s : Scan words m i j start n) (hi : i < 256) (hj : j < 2048)
    (nz : inoBlk n i j ≠ 0) :
    Scan words m i (j+1) start
      (memStore (unmark n ((inoBlk n i j).toNat - 1)) (blkAddr i j) (0 : BitVec 32)) := by
  let b := (inoBlk n i j).toNat - 1
  have pos : (inoBlk n i j).toNat ≠ 0 := fun h => nz (BitVec.eq_of_toNat_eq h)
  have hb : b < 64 * words := by have := s.inv.blk i j hi hj; unfold b; omega
  have bb := bitmapAddr_bounds (w := b/64) (by omega)
  have bi := inodeAddr_bounds hi
  have bj := blkAddr_bounds hi hj
  refine ⟨s.toFreed.step hw hi hj nz, ?_, ?_⟩
  · intro r hr hr'
    have br := blkAddr_bounds hi hr'
    have ap := blkAddr_apart hi hj hr' (by omega)
    rw [← s.suffix r (by omega) hr']
    change memLoad (memStore (unmark n b) _ _) _ 32 = _
    unfold unmark
    rw [KernelObjects.Ramfs.memLoad_memStore_apart _ _ (by omega) (by omega) (by omega),
      KernelObjects.Ramfs.memLoad_memStore_apart _ _ (by omega) (by omega) (by omega)]
    rfl
  · intro d hd
    have bd := bitmapAddr_bounds (w := d/64) (by omega)
    have eq : BlkUsed (memStore (unmark n b) (blkAddr i j) (0 : BitVec 32)) d ↔
        BlkUsed (unmark n b) d := by
      unfold BlkUsed bitmapWord
      rw [KernelObjects.Ramfs.memLoad_memStore_apart _ _ (by omega) (by omega) (by omega)]
    rw [eq, unmark_bit hw hb hd, s.bits d hd, seen_next, ← s.suffix j (Nat.le_refl _) hj]
    have e : (inoBlk n i j).toNat = d + 1 ↔ b = d := by unfold b; omega
    rw [e, not_or, and_assoc]

def ReleasedBits (words : Nat) (m n : Ram) (i : Nat) : Prop :=
  ∀ b, b < 64 * words → (BlkUsed n b ↔ BlkUsed m b ∧ ¬ Seen m i 2048 b)

theorem Scan.finish (hw : words ≤ 0x40000) (s : Scan words m i 2048 start n) (hi : i < 256)
    (f : RamWriteFrame n u [⟨(inodeAddr i).toNat,104⟩]) : ReleasedBits words m u i := by
  intro b hb
  have bb := bitmapAddr_bounds (w := b/64) (by omega)
  have bi := inodeAddr_bounds hi
  have eq : bitmapWord u (b/64) = bitmapWord n (b/64) :=
    f.memLoad_eq ⟨by omega, fun r hr => by
      obtain rfl := List.mem_singleton.mp hr; dsimp only; omega⟩
  have e := s.bits b hb
  unfold BlkUsed at e ⊢
  rw [eq]; exact e

end Kernel.Proofs.KernelTables.RuntimeInode.Release
