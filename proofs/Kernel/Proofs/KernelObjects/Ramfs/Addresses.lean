import Kernel.Proofs.KernelObjects.Ramfs.Invariants
import X86Proofs.Core.Shift

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Kernel.Proofs.KernelObjects.Ramfs

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open X86Proofs.Refine Prelude Kernel.Proofs.SymbolRegions

theorem ofNat_shl2 (j : Nat) : (BitVec.ofNat 64 j <<< 2 : Word) = BitVec.ofNat 64 (4 * j) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, show (BitVec.twoPow 64 2 : Word) = BitVec.ofNat 64 4 from rfl,
    ← BitVec.ofNat_mul, Nat.mul_comm]

theorem ofNat_shl3 (j : Nat) : (BitVec.ofNat 64 j <<< 3 : Word) = BitVec.ofNat 64 (8 * j) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, show (BitVec.twoPow 64 3 : Word) = BitVec.ofNat 64 8 from rfl,
    ← BitVec.ofNat_mul, Nat.mul_comm]

theorem idx_scale {x : Word} {i : Nat} (hi : i < 256) (hx : x.setWidth 32 = BitVec.ofNat 32 i) :
    (x.setWidth 32).setWidth 64 * 8296 = BitVec.ofNat 64 (8296 * i) := by
  have e : (BitVec.ofNat 32 i).setWidth 64 = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [hx, e, show (8296 : Word) = BitVec.ofNat 64 8296 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]

theorem blk_addr (i j : Nat) :
    BitVec.ofNat 64 (8296 * i) + BitVec.ofNat 64 j <<< 2 + 2239304 = blkAddr i j := by
  rw [ofNat_shl2, show (2239304 : Word) = BitVec.ofNat 64 2239304 from rfl, ← BitVec.ofNat_add,
    ← BitVec.ofNat_add]
  unfold blkAddr
  congr 1
  omega

theorem field_addr (i c : Nat) :
    BitVec.ofNat 64 (8296 * i) + BitVec.ofNat 64 (0x222ae0 + c) =
      inodeAddr i + BitVec.ofNat 64 c := by
  unfold inodeAddr
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
  congr 1
  omega

theorem bitmap_addr {x : BitVec 32} (hx : x ≠ 0) :
    ((x - 1) >>> 6).setWidth 64 <<< 3 + 4363008 = bitmapAddr ((x.toNat - 1) / 64) := by
  have h0 : x.toNat ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq h)
  have hlt := x.isLt
  have h1 : (x - 1).toNat = x.toNat - 1 := by bv_omega
  have e : ((x - 1) >>> 6).setWidth 64 = BitVec.ofNat 64 ((x.toNat - 1) / 64) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, h1, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
  rw [e, ofNat_shl3, show (4363008 : Word) = BitVec.ofNat 64 4363008 from rfl, ← BitVec.ofNat_add]
  unfold bitmapAddr
  congr 1
  omega

def clearMask (s : Nat) : Word := BitVec.rotateLeft 18446744073709551614 s

theorem clearMask_getLsbD {s t : Nat} (hs : s < 64) (ht : t < 64) (h : t ≠ s) :
    (clearMask s).getLsbD t = true :=
  (show ∀ s t : Fin 64, t ≠ s → (clearMask s.val).getLsbD t.val = true by decide +kernel)
    ⟨s, hs⟩ ⟨t, ht⟩ (fun e => h (congrArg Fin.val e))

theorem shiftCount_blk {x : BitVec 32} (hx : x ≠ 0) :
    shiftCount 64 ((x - 1).setWidth 8) = (x.toNat - 1) % 64 := by
  have h0 : x.toNat ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq h)
  have := x.isLt
  have h1 : (x - 1).toNat = x.toNat - 1 := by bv_omega
  simp only [shiftCount, ite_true, BitVec.toNat_setWidth, h1]
  omega

theorem size_addr (i : Nat) : BitVec.ofNat 64 (8296 * i) + 2239208 = inodeAddr i + 8 :=
  field_addr i 8

theorem id_addr (i : Nat) : BitVec.ofNat 64 (8296 * i) + 2239200 = inodeAddr i := by
  have h := field_addr i 0
  rw [show inodeAddr i + BitVec.ofNat 64 0 = inodeAddr i from BitVec.add_zero _] at h
  exact h
theorem mode_addr (i : Nat) : BitVec.ofNat 64 (8296 * i) + 2239216 = inodeAddr i + 16 :=
  field_addr i 16
theorem uid_addr (i : Nat) : BitVec.ofNat 64 (8296 * i) + 2239220 = inodeAddr i + 20 :=
  field_addr i 20
theorem parent_addr (i : Nat) : BitVec.ofNat 64 (8296 * i) + 2239224 = inodeAddr i + 24 :=
  field_addr i 24
theorem nlink_addr (i : Nat) : BitVec.ofNat 64 (8296 * i) + 2239228 = inodeAddr i + 28 :=
  field_addr i 28
theorem refs_addr (i : Nat) : BitVec.ofNat 64 (8296 * i) + 2239232 = inodeAddr i + 32 :=
  field_addr i 32
theorem name_addr (i : Nat) : BitVec.ofNat 64 (8296 * i) + 2239240 = inodeAddr i + 40 :=
  field_addr i 40

theorem inodeAddr_succ (i : Nat) : inodeAddr i + 8296 = inodeAddr (i + 1) := by
  have e : 0x222ae0 + 8296 * i + 8296 = 0x222ae0 + 8296 * (i + 1) := by omega
  show BitVec.ofNat 64 _ + BitVec.ofNat 64 8296 = _
  rw [← BitVec.ofNat_add, e]
  rfl

theorem zext_scale (x : BitVec 32) : x.setWidth 64 * 8296 = BitVec.ofNat 64 (8296 * x.toNat) := by
  have e : x.setWidth 64 = BitVec.ofNat 64 x.toNat := by
    apply BitVec.eq_of_toNat_eq
    have := x.isLt
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [e, show (8296 : Word) = BitVec.ofNat 64 8296 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]

theorem low8_mergeGPR (b : BitVec 8) (x : Word) : (mergeGPR 8 b x).setWidth 8 = b := by
  rw [setWidth_mergeGPR b x (Nat.le_refl 8) (by decide), BitVec.setWidth_eq]

theorem zext32_low (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [BitVec.toNat_setWidth]
  omega

theorem ofNat32_toNat {i : Nat} (h : i < 256) : (BitVec.ofNat 32 i).toNat = i := by
  rw [BitVec.toNat_ofNat]
  omega

end Kernel.Proofs.KernelObjects.Ramfs
