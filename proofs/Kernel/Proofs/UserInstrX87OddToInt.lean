import X86Proofs.Core.FloatTotal.Rounding
import X86Proofs.Core.X87Mem

namespace Kernel.Proofs.Direct.UserInstr.X87Odd.ToInt
open X86Proofs X86Proofs.FloatTotal
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
set_option pp.structureInstances false

open X86 X86.Machine X86.Helpers X86.Runtime
open scoped X86.Runtime.Syntax

private theorem exponent_setMantissa (x : F80_Type) (m : Bits 64) :
    F80_Type.Exponent (F80_Type.setMantissa x m) = F80_Type.Exponent x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (BitVec.extractLsb' 64 15 (setSlice x 0 64 m)).getLsbD i =
    (BitVec.extractLsb' 64 15 x).getLsbD i
  simp only [BitVec.getLsbD_extractLsb', getLsbD_setSlice _ _ _ _ _ (by omega : 64 + i < 80),
    show ¬ (0 ≤ 64 + i ∧ 64 + i < 0 + 64) by omega, ite_false]

private abbrev exp80 (x : F80_Type) : Int := Unsigned (F80_Type.Exponent x)

private theorem shiftR (x : Bits n) (h : 0 ≤ n) (hc : 0 ≤ k) :
    Std.Bits.Shift_Right_Logical (size := n) x k =
      .ok (if k.toNat < n.toNat then x >>> k.toNat else 0) := by
  simpa only [Int.toNat_of_nonneg hc] using shiftRightLogical_run (size := n) x k.toNat h

private theorem shiftL (x : Bits n) (h : 0 ≤ n) (hc : 0 ≤ k) :
    Std.Bits.Shift_Left_Logical (size := n) x k =
      .ok (if k.toNat < n.toNat then x <<< k.toNat else 0) := by
  simpa only [Int.toNat_of_nonneg hc] using shiftLeftLogical_run (size := n) x k.toNat h

private def shifted (v : Bits 64) (k : Int) (left : Bool) : Bits 64 :=
  if k.toNat < 64 then (if left then v <<< k.toNat else v >>> k.toNat) else 0

private theorem shr64 (x : Bits 64) (hc : 0 ≤ k) :
    Std.Bits.Shift_Right_Logical (size := 64) x k = .ok (shifted x k false) :=
  shiftR x (by decide) hc

private theorem shl64 (x : Bits 64) (hc : 0 ≤ k) :
    Std.Bits.Shift_Left_Logical (size := 64) x k = .ok (shifted x k true) :=
  shiftL x (by decide) hc

private theorem exp_inc (x : F80_Type) (m : Bits 64) (small : exp80 x < 16446) :
    exp80 x ≤ exp80 (F80_Type.setMantissa (F80_Type.setExponent x (F80_Type.Exponent x + 1)) m) := by
  have set (e : Bits 15) : F80_Type.Exponent (F80_Type.setExponent x e) = e := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change (BitVec.extractLsb' 64 15 (setSlice x 64 15 e)).getLsbD i = _
    rw [BitVec.getLsbD_extractLsb',getLsbD_setSlice _ _ _ _ _ (by omega : 64+i < 80),
      ite_eq_left (by omega),Nat.add_sub_cancel_left]
    change i < 15 at hi
    simp [hi]
  simp only [exp80,exponent_setMantissa,set,unsigned_eq,BitVec.toNat_add] at small ⊢
  change (↑(F80_Type.Exponent x).toNat : Int) ≤ ↑(((F80_Type.Exponent x).toNat + 1) % 32768)
  omega

private theorem round_finite (x : F80_Type) (rc : Bits 2)
    (h : fp87Class x = .FP87_Class_Normal ∨ fp87Class x = .FP87_Class_Denormal) :
    Returns (Emulate_FRNDINT x rc)
      (fun v => 16383 ≤ exp80 x → exp80 x ≤ exp80 v.1) := by
  have hc : ((fp87Class x == .FP87_Class_Normal) || (fp87Class x == .FP87_Class_Denormal)) = true := by
    rcases h with h | h <;> rw [h] <;> decide
  have fpOne : FP87.One 0 = .ok (0x3fff8000000000000000#80) := rfl
  have length : Std.Bits.Length (size := 64) (F80_Type.Mantissa x) = .ok 64 := rfl
  have remembered : (liftM (remember (Std.Bits.Length (size := 64) (F80_Type.Mantissa x))) :
      FloatTotal.Result _) = .ok ⟨64, length⟩ := rfl
  unfold Emulate_FRNDINT
  rw [classify_eq, ok_bind, pure_bind, assert_of_true hc, pure_bind, fpOne, ok_bind]
  simp only [remembered, ok_bind]
  simp (disch := decide) only [shr64, stdZero_eq_pure, pure_bind, ok_bind,
    show Unsigned (F80_Type.Exponent 0x3fff8000000000000000#80) = (16383 : Int) from rfl]
  split
  · exact ⟨_, rfl, fun _ => Int.le_refl _⟩
  · rename_i small
    split
    · rename_i below
      split <;> exact ⟨_, rfl, by intro he; exact False.elim ((Int.not_lt_of_ge he) (of_decide_eq_true below))⟩
    · rename_i above
      have hcut : 0 < 16383 + 64 - 1 - exp80 x := by
        change ¬ decide (exp80 x ≥ 16383 + 64 - 1) = true at small
        have := of_decide_eq_false (Bool.eq_false_iff.mpr small)
        omega
      have hcut0 : 0 ≤ 16383 + 64 - 1 - Unsigned (F80_Type.Exponent x) := Int.le_of_lt hcut
      have hhalf : 0 ≤ 16383 + 64 - 1 - Unsigned (F80_Type.Exponent x) - 1 := by
        change 0 ≤ 16383 + 64 - 1 - exp80 x - 1
        omega
      have bound : exp80 x < 16446 := by omega
      simp (disch := first | exact hhalf | exact hcut0 | decide) only [shr64, shl64,
        stdAllOnes_eq_pure, stdIsZero_eq_ok, stdZeroExtend_eq_pure, pure_bind, ok_bind]
      split
      · refine ⟨_, rfl, ?_⟩
        intro _
        exact exp_inc x (F80_Type.Mantissa 0x3fff8000000000000000#80) bound
      · refine ⟨_, rfl, ?_⟩
        intro _
        simp only [exp80,exponent_setMantissa,Int.le_refl]

private theorem rounded_finite (x : F80_Type) (rc : Bits 2)
    (h : fp87Class x = .FP87_Class_Normal ∨ fp87Class x = .FP87_Class_Denormal) :
    Returns (FP87.Round_To_Integer x rc)
      (fun v => 16383 ≤ exp80 x → exp80 x ≤ exp80 v.1) := by
  obtain ⟨⟨r, up, flags⟩, hr, he⟩ := round_finite x rc h
  rcases h with hc | hc <;>
    simp (disch := decide) only [FP87.Round_To_Integer, stdZero_eq_pure, pure_bind, classify_eq,
      ok_bind, hc, hr] <;>
    exact ⟨_, rfl, he⟩

private theorem range_finite (x : F80_Type) (rc : Bits 2) (w : Int) (hw : w = 16 ∨ w = 32 ∨ w = 64)
    (h : fp87Class x = .FP87_Class_Normal ∨ fp87Class x = .FP87_Class_Denormal) :
    Returns (FP87.In_Integer_Range x rc w) (fun yes => yes = true → exp80 x ≤ 16383 + w - 1) := by
  obtain ⟨⟨r, up, flags⟩, hr, he⟩ := rounded_finite x rc h
  have hc : ((fp87Class x == .FP87_Class_Denormal) || (fp87Class x == .FP87_Class_Normal)) = true := by
    rcases h with h | h <;> rw [h] <;> decide
  have hw' : (w == 16 || w == 32 || w == 64) = true := by rcases hw with rfl | rfl | rfl <;> decide
  simp (disch := decide) only [FP87.In_Integer_Range, assert_of_true hw', pure_bind, classify_eq,
    ok_bind, assert_of_true hc, hr, stdIsZero_eq_ok]
  by_cases large : 16383 + w - 1 < exp80 x
  · have hx : 16383 ≤ exp80 x := by rcases hw with rfl | rfl | rfl <;> omega
    have hotter : (decide (Unsigned (F80_Type.Exponent r) > Unsigned (0x3fff : Bits 16) + w - 1)) = true := by
      exact decide_eq_true (Int.lt_of_lt_of_le large (he hx))
    simp only [hotter, show ∀ a : Bool, (true or a) = true by decide, ↓reduceIte]
    exact ⟨false, rfl, fun h => nomatch h⟩
  · split <;> exact ⟨_, rfl, fun _ => Int.le_of_not_gt large⟩

theorem integerTotal (x : F80_Type) (rc : Bits 2) (w : Int) (hw : w = 16 ∨ w = 32 ∨ w = 64) :
    Total (FP87.Convert_To_Integer x rc w true) := by
  have hw0 : 0 ≤ w := by rcases hw with rfl | rfl | rfl <;> decide
  have hw' : (w == 16 || w == 32 || w == 64) = true := by rcases hw with rfl | rfl | rfl <;> decide
  simp (disch := decide) only [FP87.Convert_To_Integer, assert_of_true hw', pure_bind, classify_eq,
    ok_bind, stdZero_eq_pure (size := 6)]
  cases hc : fp87Class x <;> try (rcases hw with rfl | rfl | rfl <;> exact ⟨_, rfl, trivial⟩)
  all_goals
    have hf : fp87Class x = .FP87_Class_Normal ∨ fp87Class x = .FP87_Class_Denormal := by simp [hc]
    obtain ⟨⟨r, up, flags⟩, hr, _⟩ := rounded_finite x rc hf
    obtain ⟨yes, hy, hb⟩ := range_finite x rc w hw hf
    rw [hr, ok_bind, hy, ok_bind]
    cases yes
    · rcases hw with rfl | rfl | rfl <;> exact ⟨_, rfl, trivial⟩
    · have he := hb rfl
      have hcount : 0 ≤ (if decide (exp80 x < 16383) then 16383 + w - exp80 x
          else 16383 + w - exp80 x - 1) := by split <;> omega
      dsimp only [exp80] at hcount
      rcases hw with rfl | rfl | rfl <;>
        simp (disch := first | exact hcount | decide) only [
          show Unsigned (0x3fff : Bits 16) = (16383 : Int) from rfl, shiftR, ok_bind,
          Bool.not_true, Bool.false_eq_true, ite_false, stdZero_eq_pure, pure_bind] <;>
        split <;> split <;> exact ⟨_, rfl, trivial⟩

theorem roundTotal (x : F80_Type) (rc : Bits 2) : ∃ v, FP87.Round_To_Integer x rc = .ok v := by
  cases hc : fp87Class x
  case FP87_Class_Normal =>
    obtain ⟨v,hv,_⟩ := rounded_finite x rc (.inl hc)
    exact ⟨v,hv⟩
  case FP87_Class_Denormal =>
    obtain ⟨v,hv,_⟩ := rounded_finite x rc (.inr hc)
    exact ⟨v,hv⟩
  case FP87_Class_SNaN =>
    have h : ((fp87Class x == .FP87_Class_SNaN) || (fp87Class x == .FP87_Class_QNaN)) = true := by
      rw [hc]
      rfl
    have hq : FP87.Quietize_NaN x = .ok (F80_Type.setMantissa x
        (F80_Type.Mantissa x ||| (0x4000000000000000 : Bits 64))) := by
      simp only [FP87.Quietize_NaN,classify_eq,ok_bind,pure_bind,assert_of_true h]
      rfl
    simp (disch := decide) only [FP87.Round_To_Integer,stdZero_eq_pure,pure_bind,classify_eq,
      ok_bind,hc,hq]
    exact ⟨_,rfl⟩
  all_goals
    simp (disch := decide) only [FP87.Round_To_Integer,stdZero_eq_pure,pure_bind,classify_eq,
      ok_bind,hc]
    exact ⟨_,rfl⟩

end Kernel.Proofs.Direct.UserInstr.X87Odd.ToInt
