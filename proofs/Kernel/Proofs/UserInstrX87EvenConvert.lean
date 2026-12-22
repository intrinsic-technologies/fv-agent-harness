import X86Proofs.Core.X87Mem
import Kernel.Proofs.UserInstrX87EvenRound

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

namespace Kernel.Proofs.Direct.UserInstr.Fx.X87Even
open X86 X86.Machine X86.Helpers X86Proofs
open scoped X86.Machine.Hardware X86.Runtime.Syntax

section Finite
open X86.Runtime X86Proofs.FloatTotal FP87_Class_Type

private theorem exponent_write (x : F80_Type) (e : BitVec 15) :
    (x.setExponent e).Exponent = e := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (BitVec.extractLsb' 64 15 (setSlice x 64 15 e)).getLsbD i = _
  rw [BitVec.getLsbD_extractLsb', getLsbD_setSlice _ _ _ _ _ (by omega)]
  change i < 15 at hi
  simp [hi, show 64 + i < 79 by omega]

private theorem exponent_clear (x : F80_Type) :
    F80_Type.Exponent (assignSlice x 63 1 0) = F80_Type.Exponent x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (BitVec.extractLsb' 64 15 (setSlice x 63 1 0)).getLsbD i = (x.extractLsb' 64 15).getLsbD i
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', getLsbD_setSlice _ _ _ _ _ (by omega)]
  simp [show ¬64+i < 63+1 by omega]

private def leading (v : F80_Type) := (F80_Type.Mantissa v).extractLsb' 63 1

private theorem lead_eq (v : F80_Type) : leading v = v.extractLsb' 63 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [leading,F80_Type.Mantissa,BitVec.getLsbD_extractLsb']

private def shifted (v : F80_Type) :=
  F80_Type.setExponent (F80_Type.setMantissa v (F80_Type.Mantissa v <<< 1))
    (F80_Type.Exponent v - 1)

private theorem normal (v : F80_Type) (h : leading v ≠ 0)
    (lo : 0 < (F80_Type.Exponent v).toNat) (hi : (F80_Type.Exponent v).toNat < 32767) :
    fp87Class v = FP87_Class_Normal := by
  have e : F80_Type.Exponent v ≠ 0 := by intro he;rw [he] at lo;contradiction
  have f : F80_Type.Exponent v ≠ 32767 := by intro he;rw [he] at hi;exact Nat.lt_irrefl _ hi
  have b : leading v = 1 := by
    have nz : ∀ a : BitVec 1, a ≠ 0 → a = 1 := by decide
    exact nz _ h
  rw [lead_eq] at b
  unfold F80_Type.Exponent at e f
  simp only [fp87Class, ite_eq_right f,ite_eq_right e,b,↓reduceIte]

private theorem loop (l : List Int) (v : F80_Type)
    (body : Int → F80_Type → FloatTotal.Result (ForInStep F80_Type))
    (step : ∀ k a, leading a = 0 → F80_Type.Mantissa a ≠ 0 →
      body k a = .ok (.yield (shifted a)))
    (stop : ∀ k a, leading a ≠ 0 → body k a = .ok (.done a))
    (lo : l.length < (F80_Type.Exponent v).toNat)
    (hi : (F80_Type.Exponent v).toNat < 32767)
    (live : ∃ i < 64, 64 ≤ i + l.length ∧ (F80_Type.Mantissa v).getLsbD i = true) :
    X86Proofs.FloatTotal.Returns (forIn l v body) (fun z => fp87Class z = FP87_Class_Normal) := by
  induction l generalizing v with
  | nil => obtain ⟨i,hi,low,_⟩ := live; simp only [List.length_nil] at low;omega
  | cons k ks ih =>
    rw [List.forIn_cons]
    by_cases h : leading v = 0
    · obtain ⟨i,bi,adv,bit⟩ := live
      have nz : F80_Type.Mantissa v ≠ 0 := by intro eq; simp [eq] at bit
      have lt : i < 63 := by
        apply Classical.byContradiction
        intro bad
        obtain rfl : i = 63 := by omega
        have he := congrArg (fun x : BitVec 1 => x.getLsbD 0) h
        change ((F80_Type.Mantissa v).extractLsb' 63 1).getLsbD 0 = false at he
        rw [BitVec.getLsbD_extractLsb'] at he
        change (F80_Type.Mantissa v).getLsbD 63 = false at he
        exact Bool.noConfusion (bit.symm.trans he)
      rw [step k v h nz]
      have exp : (F80_Type.Exponent (shifted v)).toNat = (F80_Type.Exponent v).toNat - 1 := by
        unfold shifted
        rw [exponent_write,BitVec.toNat_sub]
        change (32767 + (F80_Type.Exponent v).toNat) % 32768 = _
        omega
      simp only [List.length_cons] at lo adv
      refine ih (shifted v) (by omega) (by omega) ⟨i+1,by omega,by omega,?_⟩
      rw [shifted, f80Mantissa_setExponent, f80Mantissa_setMantissa]
      rw [BitVec.getLsbD_shiftLeft]
      rw [Nat.add_sub_cancel,bit]
      simp [show i+1 < 64 by omega]
    · rw [stop k v h]
      exact ⟨v,rfl,normal v h (by omega) hi⟩

private theorem write_mantissa (v : F80_Type) (m : Bits 64) :
    F80_Type.Exponent (v.setMantissa m) = v.Exponent := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (BitVec.extractLsb' 64 15 (setSlice v 0 64 m)).getLsbD i = (v.extractLsb' 64 15).getLsbD i
  rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',getLsbD_setSlice _ _ _ _ _ (by omega)]
  simp [show ¬64+i < 0+64 by omega]

theorem normalizeFinite (v : F80_Type) (nz : F80_Type.Mantissa v ≠ 0)
    (lo : 64 < (F80_Type.Exponent v).toNat) (hi : (F80_Type.Exponent v).toNat < 32767) :
    X86Proofs.FloatTotal.Returns (FP87.Normalize v) (fun z => fp87Class z = FP87_Class_Normal) := by
  unfold FP87.Normalize
  refine X86Proofs.FloatTotal.Returns.bind (loop _ _ _ ?_ ?_ ?_ hi ?_) (fun z hz => ⟨z,rfl,hz⟩)
  · intro k a lead nonzero
    have nz : (F80_Type.Mantissa a == 0) = false := beq_eq_false_iff_ne.mpr nonzero
    change BitSlice.get (F80_Type.Mantissa a) 63 1 = 0 at lead
    have sh : Std.Bits.Shift_Left_Logical (size := 64) a.Mantissa 1 =
        .ok (a.Mantissa <<< 1) := shiftLeftLogical_run _ 1 (by decide : (0:Int) ≤ 64)
    simp only [stdIsZero_eq_ok _ (by decide : (0:Int) ≤ 64),ok_bind,lead,nz,sh,write_mantissa]
    rfl
  · intro k a lead
    have h : (BitSlice.get (F80_Type.Mantissa a) 63 1 == 0) = false := beq_eq_false_iff_ne.mpr lead
    simp only [stdIsZero_eq_ok _ (by decide : (0:Int) ≤ 64),ok_bind,h]
    rfl
  · exact lo
  · apply Classical.byContradiction
    intro h
    apply nz
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have n : (F80_Type.Mantissa v).getLsbD i ≠ true := fun b => h ⟨i,hi,
      by change 64 ≤ i+64;omega,b⟩
    simp [n]

end Finite

section Converted
open X86.Runtime X86Proofs.FloatTotal FP87_Class_Type

private theorem clear_fraction (v : F80_Type) :
    (F80_Type.Mantissa (assignSlice v 63 1 0)).extractLsb' 0 63 =
    (F80_Type.Mantissa v).extractLsb' 0 63 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((BitVec.extractLsb' 0 64 (setSlice v 63 1 0)).extractLsb' 0 63).getLsbD i =
    ((v.extractLsb' 0 64).extractLsb' 0 63).getLsbD i
  simp only [BitVec.getLsbD_extractLsb',Nat.zero_add,getLsbD_setSlice _ _ _ _ _ (by omega : i < 80),
    show ¬ (63 ≤ i ∧ i < 63 + 1) by omega,ite_false]

private theorem subnormal (v : F80_Type) (e : BitVec 15)
    (lo : 64 < e.toNat) (hi : e.toNat < 32767)
    (nz : 0 < ((F80_Type.Mantissa v).extractLsb' 0 63).toNat) :
    (F80_Type.Mantissa (v.setExponent e) == 0) = false ∧
    X86Proofs.FloatTotal.Returns (FP87.Normalize (assignSlice (v.setExponent e) 63 1 0))
      (fun z => fp87Class z = FP87_Class_Normal) := by
  constructor
  · rw [beq_eq_false_iff_ne, f80Mantissa_setExponent]
    intro eq
    rw [eq] at nz
    exact Nat.lt_irrefl _ nz
  apply normalizeFinite
  · intro eq
    rw [← f80Mantissa_setExponent v e, ← clear_fraction,eq] at nz
    exact Nat.lt_irrefl _ nz
  · rwa [exponent_clear,exponent_write]
  · rwa [exponent_clear,exponent_write]

private theorem fraction32 (s : BitVec 1) (f : BitVec 23) (hf : ¬ (f == 0) = true) :
    let v : F80_Type := concatBits (leftSize := 1) (rightSize := 79) s
      (concatBits (leftSize := 15) (rightSize := 64) 0
        (concatBits (leftSize := 24) (rightSize := 40)
          (concatBits (leftSize := 1) (rightSize := 23) 1 f) 0))
    0 < ((F80_Type.Mantissa v).extractLsb' 0 63).toNat := by
  let m := concatBits (leftSize := 1) (rightSize := 23) 1 f
  let l := concatBits (leftSize := 24) (rightSize := 40) m 0
  let q := concatBits (leftSize := 15) (rightSize := 64) 0 l
  have E : concatBits (leftSize := 1) (rightSize := 79) s q =
      s ++ (0#15 ++ ((1#1 ++ f) ++ 0#40)) := by
    rw [show concatBits (leftSize := 1) (rightSize := 79) s q = s ++ q from
          ofNat_shiftLeft_add_eq_append_any s q,
        show q = 0#15 ++ l from ofNat_shiftLeft_add_eq_append_any 0#15 l,
        show l = m ++ 0#40 from ofNat_shiftLeft_add_eq_append_any m 0#40,
        show m = 1#1 ++ f from ofNat_shiftLeft_add_eq_append_any 1#1 f]
  dsimp only
  rw [E]
  apply Nat.pos_of_ne_zero
  intro h
  have zero : (((s ++ (0#15 ++ ((1#1 ++ f) ++ 0#40))).extractLsb' 0 64).extractLsb' 0 63) = 0 :=
    BitVec.eq_of_toNat_eq h
  apply hf
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' := congrArg (fun z : BitVec 63 => z.getLsbD (i+40)) zero
  simp only [BitVec.getLsbD_extractLsb',Nat.zero_add,BitVec.getLsbD_append,
    show i + 40 < 63 by omega,show i+40 < 64 by omega,show i+40 < 15+((1+23)+40) by omega,
    show ¬ i+40 < 40 by omega,Nat.add_sub_cancel,
    hi,decide_true,Bool.true_and,↓reduceIte] at hi'
  simpa using hi'

private theorem fraction64 (s : BitVec 1) (f : BitVec 52) (hf : ¬ (f == 0) = true) :
    let v : F80_Type := concatBits (leftSize := 1) (rightSize := 79) s
      (concatBits (leftSize := 15) (rightSize := 64) 0
        (concatBits (leftSize := 53) (rightSize := 11)
          (concatBits (leftSize := 1) (rightSize := 52) 1 f) 0))
    0 < ((F80_Type.Mantissa v).extractLsb' 0 63).toNat := by
  let m := concatBits (leftSize := 1) (rightSize := 52) 1 f
  let l := concatBits (leftSize := 53) (rightSize := 11) m 0
  let q := concatBits (leftSize := 15) (rightSize := 64) 0 l
  have E : concatBits (leftSize := 1) (rightSize := 79) s q =
      s ++ (0#15 ++ ((1#1 ++ f) ++ 0#11)) := by
    rw [show concatBits (leftSize := 1) (rightSize := 79) s q = s ++ q from
          ofNat_shiftLeft_add_eq_append_any s q,
        show q = 0#15 ++ l from ofNat_shiftLeft_add_eq_append_any 0#15 l,
        show l = m ++ 0#11 from ofNat_shiftLeft_add_eq_append_any m 0#11,
        show m = 1#1 ++ f from ofNat_shiftLeft_add_eq_append_any 1#1 f]
  dsimp only
  rw [E]
  apply Nat.pos_of_ne_zero
  intro h
  have zero : (((s ++ (0#15 ++ ((1#1 ++ f) ++ 0#11))).extractLsb' 0 64).extractLsb' 0 63) = 0 :=
    BitVec.eq_of_toNat_eq h
  apply hf
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' := congrArg (fun z : BitVec 63 => z.getLsbD (i+11)) zero
  simp only [BitVec.getLsbD_extractLsb',Nat.zero_add,BitVec.getLsbD_append,
    show i + 11 < 63 by omega,show i+11 < 64 by omega,show i+11 < 15+((1+52)+11) by omega,
    show ¬ i+11 < 11 by omega,Nat.add_sub_cancel,
    hi,decide_true,Bool.true_and,↓reduceIte] at hi'
  simpa using hi'

private def FlagOK (m : FloatTotal.Result (F80_Type × Bool)) :=
  ∀ p, m = .ok p → p.2 = true → fp87Class p.1 = FP87_Class_Normal

private theorem flagResult {m : FloatTotal.Result (F80_Type × Bool)} {p : F80_Type × Bool}
    (eq : m = .ok p) (h : FlagOK m) : p.2 = true → fp87Class p.1 = FP87_Class_Normal := h p eq

private theorem unflagged (x : F80_Type) : FlagOK (pure (x,false)) := by
  intro p h
  obtain rfl := Except.ok.inj h
  simp

private theorem flagBranch {c : Prop} [Decidable c] {x y : FloatTotal.Result (F80_Type × Bool)}
    (yes : c → FlagOK x) (no : ¬ c → FlagOK y) : FlagOK (if c then x else y) := by
  split
  · exact yes (by assumption)
  · exact no (by assumption)

private theorem flagged (v : F80_Type) (e : BitVec 15)
    (lo : 64 < e.toNat) (hi : e.toNat < 32767)
    (nz : 0 < ((F80_Type.Mantissa v).extractLsb' 0 63).toNat) :
    FlagOK (if (!(F80_Type.Mantissa (v.setExponent e) == 0)) then do
        let z ← FP87.Normalize (assignSlice (v.setExponent e) 63 1 0)
        pure (z,true)
      else pure (v.setExponent e,true)) := by
  obtain ⟨ne,z,hz,hn⟩ := subnormal v e lo hi nz
  simp only [ne,Bool.not_false,↓reduceIte,hz,ok_bind]
  intro p h _
  obtain rfl := Except.ok.inj h
  exact hn

set_option maxHeartbeats 250000 in
private theorem from32 (x : BitVec 32) :
    let z := x87FromFloat (size := 32) x
    z.2 = true → fp87Class z.1 = FP87_Class_Normal := by
  have hs := fp87ConvertFromFloat_eq32 x
  generalize x87FromFloat (size := 32) x = p at hs ⊢
  unfold FP87.Convert_From_Float at hs
  simp (disch := decide) only [Int.reduceBEq, Bool.true_or, assert_of_true, pure_bind, ↓reduceIte,
    requireSliceLow_bitVec_eq_pure, stdZero_eq_pure, stdZeroExtend_eq_pure, stdAllOnes_eq_pure,
    stdIsZero_eq_ok,ok_bind,Int.reduceSub] at hs
  refine flagResult hs ?_
  refine flagBranch (fun _ => unflagged _) (fun _ => ?_)
  refine flagBranch (fun _ => ?_) (fun _ => unflagged _)
  refine flagBranch (fun _ => unflagged _) (fun hf => ?_)
  exact flagged _ (16257#15) (by decide) (by decide) (fraction32 (x.extractLsb' 31 1) _ hf)

set_option maxHeartbeats 250000 in
private theorem from64 (x : BitVec 64) :
    let z := x87FromFloat (size := 64) x
    z.2 = true → fp87Class z.1 = FP87_Class_Normal := by
  have hs := fp87ConvertFromFloat_eq64 x
  generalize x87FromFloat (size := 64) x = p at hs ⊢
  unfold FP87.Convert_From_Float at hs
  simp (config := {maxSteps := 180000}) (disch := decide) only [Int.reduceBEq, Bool.false_eq_true, Bool.false_or, assert_of_true, pure_bind, ↓reduceIte,
    requireSliceLow_bitVec_eq_pure, stdZero_eq_pure, stdZeroExtend_eq_pure, stdAllOnes_eq_pure,
    stdIsZero_eq_ok,ok_bind,Int.reduceSub] at hs
  refine flagResult hs ?_
  refine flagBranch (fun _ => unflagged _) (fun _ => ?_)
  refine flagBranch (fun _ => ?_) (fun _ => unflagged _)
  refine flagBranch (fun _ => unflagged _) (fun hf => ?_)
  exact flagged _ (15361#15) (by decide) (by decide) (fraction64 (x.extractLsb' 63 1) _ hf)

theorem flaggedNormal (n : Int) (hn : n = 32 ∨ n = 64) (x : BitVec n.toNat) :
    let z := x87FromFloat (size := n) x
    z.2 = true → fp87Class z.1 = FP87_Class_Normal := by
  rcases hn with rfl | rfl
  · exact from32 x
  · exact from64 x

end Converted

theorem flaggedOk (n : Int) (hn : n = 32 ∨ n = 64) (x : BitVec n.toNat) :
    Flagged (x87FromFloat (size := n) x).1 (x87FromFloat (size := n) x).2 :=
  fun h => .inl (flaggedNormal n hn x h)

end Kernel.Proofs.Direct.UserInstr.Fx.X87Even
