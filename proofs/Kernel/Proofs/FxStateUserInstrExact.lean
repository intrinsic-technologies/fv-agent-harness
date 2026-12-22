import X86.Helpers.Emulate_FADD
import X86Proofs.Core.FloatTotal.Rounding

set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 8192

namespace Kernel.Proofs.Direct.UserInstr.Fx.Arith

open X86 X86.Helpers X86Proofs X86Proofs.FloatTotal

private theorem expo_pos (v : F80_Type) (h : (v.Exponent == 0) = false) :
    1 ≤ Runtime.Unsigned v.Exponent := by
  simp at h
  have ne : v.Exponent.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
  simp only [Runtime.Unsigned]
  omega

private theorem lower (u v : Int) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    -16445 ≤ (if decide (u < v) then u else v) - 16383 - (64 - 1) := by
  split <;> omega

theorem exactSum (a b : F80_Type) (sub : Bool) :
    ∃ p, Emulate_FP87_ExactSum a b sub = .ok p ∧ -16445 ≤ p.2 := by
  have left (u v : Int) : 0 ≤ u - (if decide (u < v) then u else v) := by
    split <;> simp_all only [decide_eq_true_eq] <;> omega
  have right (u v : Int) : 0 ≤ v - (if decide (u < v) then u else v) := by
    split <;> simp_all only [decide_eq_true_eq] <;> omega
  unfold Emulate_FP87_ExactSum
  cases ha : (a.Exponent == 0) <;> cases hb : (b.Exponent == 0) <;>
    simp (disch := decide) only [FP87.One, pure_bind, stdIsZero_eq_ok, ok_bind, ha, hb,
      Bool.false_eq_true, ↓reduceIte, stdExp_two_eq_ok _ (left _ _),
      stdExp_two_eq_ok _ (right _ _)] <;>
    refine ⟨_, rfl, ?_⟩ <;> apply lower <;> first | exact Int.le_refl 1 | exact expo_pos _ (by assumption)

open X86.Runtime
open scoped X86.Runtime.Syntax

theorem leading_ok {w : Int} (hw : 0 ≤ w) (x : Bits w) :
    Std.Bits.Count_Leading_Zero_Bits x = .ok (leadingZeros x : Int) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hw
  exact countLeadingZeroBits_run n x

private theorem rational_ok (n d c : Int) (rc : Bits 2) (s : Runtime.Bit) (hd : 0 < d) :
    Total (Emulate_Round_Rational n d c rc s) := by
  unfold Emulate_Round_Rational
  by_cases hc : c ≤ 0
  · have hn : 0 ≤ -c := by omega
    simp only [hd, hc, decide_true, assert_of_true, pure_bind, ↓reduceIte, stdExp_two_eq_ok _ hn,
      ok_bind, stdTruncatedDivide_eq_pure _ d (by omega),
      stdTruncatedRemainder_eq_pure _ d (by omega), stdTruncatedDivide_eq_pure _ 2 (by decide),
      stdTruncatedRemainder_eq_pure _ 2 (by decide)]
    split <;> exact ⟨_, rfl, trivial⟩
  · have hn : 0 ≤ c := by omega
    have hp : d * ((2 ^ c.toNat : Nat) : Int) ≠ 0 :=
      Int.ne_of_gt (Int.mul_pos hd (by exact_mod_cast Nat.two_pow_pos c.toNat))
    simp only [hd, hc, decide_true, decide_false, assert_of_true, pure_bind, ↓reduceIte,
      show ∀ b : Bool, (b &&& false) = false by decide, Bool.false_eq_true, stdExp_two_eq_ok _ hn, ok_bind,
      stdTruncatedDivide_eq_pure _ _ hp, stdTruncatedRemainder_eq_pure _ _ hp,
      stdTruncatedDivide_eq_pure _ 2 (by decide), stdTruncatedRemainder_eq_pure _ 2 (by decide)]
    exact ⟨_, rfl, trivial⟩

def rational (n d c : Int) (rc : Bits 2) (s : Runtime.Bit) :=
  (Emulate_Round_Rational n d c rc s).toOption.getD default

theorem rational_eq (n d c : Int) (rc : Bits 2) (s : Runtime.Bit) (hd : 0 < d) :
    Emulate_Round_Rational n d c rc s = .ok (rational n d c rc s) := by
  obtain ⟨v, hv, _⟩ := rational_ok n d c rc s hd
  unfold rational
  rw [hv]
  rfl

end Kernel.Proofs.Direct.UserInstr.Fx.Arith
