import X86Proofs.Instructions.Cmp.Operation
import X86Proofs.Core.Operand
import X86Proofs.Instructions.Add.Operation

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Kernel.Proofs.KernelObjects.Proc

open X86 X86.Machine X86Proofs

abbrev Word := BitVec 64

def slotOf (p : Word) : BitVec 32 := BitVec.setWidth 32 ((p - 2150928) >>> 4) * 3089362441

def inodeRefs (c : BitVec 32) : Word := BitVec.setWidth 64 c * 8296 + 2239232

theorem inodeRefs_toNat {c : BitVec 32} (h : c.toNat < 256) :
    (inodeRefs c).toNat = c.toNat * 8296 + 2239232 := by
  unfold inodeRefs
  have h7 : c.toNat * 8296 + 2239232 < 18446744073709551616 := by omega
  have h4 : c.toNat * 8296 < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h7
  have h1 : (BitVec.setWidth 64 c).toNat = c.toNat := by
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : (BitVec.setWidth 64 c * 8296).toNat =
      ((BitVec.setWidth 64 c).toNat * (8296 : BitVec 64).toNat) % 18446744073709551616 :=
    BitVec.toNat_mul _ _
  have h3 : (8296 : BitVec 64).toNat = 8296 := rfl
  rw [h3, h1, Nat.mod_eq_of_lt h4] at h2
  have h5 : (BitVec.setWidth 64 c * 8296 + 2239232).toNat =
      ((BitVec.setWidth 64 c * 8296).toNat + (2239232 : BitVec 64).toNat) %
        18446744073709551616 := BitVec.toNat_add _ _
  have h6 : (2239232 : BitVec 64).toNat = 2239232 := rfl
  rw [h6, h2, Nat.mod_eq_of_lt h7] at h5
  exact h5

def exitOff (j : Nat) : Word := BitVec.ofNat 64 (18446744073709537024 + 912 * j)

theorem exitOff_succ (j : Nat) : exitOff j + 912 = exitOff (j + 1) := by
  unfold exitOff
  have h : 18446744073709537024 + 912 * (j + 1) = (18446744073709537024 + 912 * j) + 912 := by
    omega
  rw [h]
  exact (BitVec.ofNat_add (18446744073709537024 + 912 * j) 912).symm

theorem exitOff_last : exitOff 15 + 912 = (0 : Word) := by decide

theorem exitOff_ne {j : Nat} (h : j < 15) : exitOff j + 912 ≠ (0 : Word) := by
  rw [exitOff_succ]
  intro hc
  have h1 := congrArg BitVec.toNat hc
  unfold exitOff at h1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
  have h2 : (0 : Word).toNat = 0 := by decide
  omega

theorem addSpec_ZF_word (x y : Word) : (addSpec x y).snd.ZF = (x + y == 0) := by rfl

theorem forkIdx_succ (i : Nat) (hi : i < 16) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 i : Word) + 1) =
      BitVec.ofNat 64 (i + 1) :=
  (show ∀ k : Fin 16, BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 k.val : Word) + 1) =
    BitVec.ofNat 64 (k.val + 1) by decide +kernel) ⟨i, hi⟩

def forkOff (i : Nat) : Word := BitVec.ofNat 64 (912 * i)

theorem forkTfDst_toNat {i k : Nat} (hi : i < 16) (hk : k < 86) :
    (forkOff i + BitVec.ofNat 64 (8 * k) + 2150928).toNat = 912 * i + 8 * k + 2150928 := by
  show (BitVec.ofNat 64 (912 * i) + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 2150928).toNat = _
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
  omega

end Kernel.Proofs.KernelObjects.Proc
