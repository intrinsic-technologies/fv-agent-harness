import Kernel.Proofs.UserInstrX87OddD9Sqrt
import Kernel.Proofs.UserInstrLive
import Kernel.Proofs.UserInstrX87OddScale

namespace Kernel.Proofs.Direct.UserInstr.X87Odd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Fx
open Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Statement
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

def ReductionFixed (inst : Bindings) : Prop :=
  inst.remainderReduction (σ := Uart.Bus) = .fixed 0

theorem reductionFixed {e : PlatformEnv} (h : EnvValid c6iMetalLayout e) (b : PlatformState) :
    ReductionFixed (bindAt e b) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,red,_⟩ := h.1
  exact red (σ := Uart.Bus)

theorem pow2_pos (k : Nat) : (0 : Int) < ((2 ^ k : Nat) : Int) := by
  have := Nat.two_pow_pos k
  omega

theorem mul_pow_ne (a : Int) (ha : 0 < a) (k : Nat) : a * ((2 ^ k : Nat) : Int) ≠ 0 :=
  Int.mul_ne_zero (by omega) (by have := pow2_pos k; omega)

theorem mul_one_ne (a : Int) (ha : 0 < a) : a * 1 ≠ 0 := by omega

theorem Uniform.expBind {β : Type} (k : Int) {f : Int → Action β} (hk : 0 ≤ k)
    (h : Uniform (f ((2 ^ k.toNat : Nat) : Int))) :
    Uniform (liftM (Std.Integer.Exp 2 k) >>= f) := by
  rw [stdExp_two_eq_ok k hk,liftM_ok,pure_bind]
  exact h

theorem Uniform.clzBind {β : Type} (x : BitVec 64) {f : Int → Action β}
    (h : Uniform (f (leadingZeros x : Int))) :
    Uniform (liftM (Std.Bits.Count_Leading_Zero_Bits (size := 64) x) >>= f) := by
  rw [clz64 x,liftM_ok,pure_bind]
  exact h

theorem Uniform.tdivBind {β : Type} (a b : Int) {f : Int → Action β} (hb : b ≠ 0)
    (h : Uniform (f (a.tdiv b))) :
    Uniform ((Std.Integer.Truncated_Divide a b : Action Int) >>= f) := by
  rw [stdTruncatedDivide_eq_pure a b hb,pure_bind]
  exact h

theorem Uniform.tmodBind {β : Type} (a b : Int) {f : Int → Action β} (hb : b ≠ 0)
    (h : Uniform (f (a.tmod b))) :
    Uniform ((Std.Integer.Truncated_Remainder a b : Action Int) >>= f) := by
  rw [stdTruncatedRemainder_eq_pure a b hb,pure_bind]
  exact h

variable [inst : Bindings]

theorem reduction_eq (hf : ReductionFixed inst) (x y : F80_Type) (nearest : Bool) :
    (Select_FP87_Remainder_Reduction x y nearest : Action _) = pure 0 := by
  unfold Select_FP87_Remainder_Reduction
  rw [show inst.remainderReduction (σ := Uart.Bus) = _ from hf]
  rfl

theorem reductionOf {i : Fin 16} {s : BusCpu} (d : DecoderState inst i s) : ReductionFixed inst := by
  obtain ⟨e,a,env,rfl⟩ := d.platform
  exact reductionFixed env a

omit inst in
theorem minLeft (a b : Int) : 0 ≤ a - (if decide (a < b) = true then a else b) := by
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega

omit inst in
theorem minRight (a b : Int) : 0 ≤ b - (if decide (a < b) = true then a else b) := by
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega

omit inst in
theorem clzExp (n : Nat) : 0 ≤ (64 : Int) - 1 - ((64 : Int) - 1 - (n : Int)) := by omega

omit inst in
theorem Uniform.isZeroBind {β : Type} {n : Int} (e : Runtime.Bits n) (hn : 0 ≤ n)
    {f : Bool → Action β} (h : Uniform (f (e == 0))) :
    Uniform (liftM (Std.Bits.Is_Zero e) >>= f) := by
  rw [stdIsZero_eq_ok e hn,liftM_ok,pure_bind]
  exact h

omit inst in
theorem oneLe (e : Runtime.Bits 15) :
    1 ≤ (if (e == 0) = true then (1 : Int) else Runtime.Unsigned e) := by
  split
  · exact Int.le_refl 1
  · rename_i h
    have hne : e.toNat ≠ 0 := by
      intro h0
      apply h
      have : e = 0 := BitVec.eq_of_toNat_eq (by simpa using h0)
      simp [this]
    simp only [unsigned_eq]
    omega

omit inst in
theorem minSub (a b c : Int) (ha : c ≤ a) (hb : c ≤ b) :
    0 ≤ (if decide (a < b) = true then a else b) - c := by
  split <;> omega

omit inst in
theorem tdivMod (N D : Int) (hN : 0 ≤ N) (hD : 0 < D) :
    D * N.tdiv D + N.tmod D = N ∧ 0 ≤ N.tmod D ∧ N.tmod D < D ∧ 0 ≤ N.tdiv D := by
  rw [Int.tdiv_eq_ediv_of_nonneg hN,Int.tmod_eq_emod_of_nonneg hN]
  exact ⟨Int.mul_ediv_add_emod N D,Int.emod_nonneg N (by omega),Int.emod_lt_of_pos N hD,
    Int.ediv_nonneg hN (by omega)⟩

omit inst in
theorem remTrunc (N D : Int) (hN : 0 ≤ N) (hD : 0 < D) :
    0 ≤ N - D * N.tdiv D ∧ N - D * N.tdiv D < D ∧ N - D * N.tdiv D ≤ N := by
  obtain ⟨h1,h2,h3,h4⟩ := tdivMod N D hN hD
  have : 0 ≤ D * N.tdiv D := Int.mul_nonneg (by omega) h4
  omega

omit inst in
theorem remInc (N D : Int) (hN : 0 ≤ N) (hD : 0 < D) (hinc : D ≤ 2 * N.tmod D) :
    0 ≤ D * (N.tdiv D + 1) - N ∧ D * (N.tdiv D + 1) - N ≤ N.tmod D ∧ N.tmod D ≤ N ∧
      N.tmod D < D := by
  obtain ⟨h1,h2,h3,h4⟩ := tdivMod N D hN hD
  have hm : D * (N.tdiv D + 1) = D * N.tdiv D + D := by rw [Int.mul_add,Int.mul_one]
  have : 0 ≤ D * N.tdiv D := Int.mul_nonneg (by omega) h4
  omega

omit inst in
theorem subLeft (ex B : Int) (h : 1 ≤ ex) : 1 - B - (64 - 1) ≤ ex - B - (64 - 1) := by omega

omit inst in
theorem subRightZero (ey B : Int) (h : 1 ≤ ey) : 1 - B - (64 - 1) ≤ ey - B - (64 - 1) + 0 := by
  omega

omit inst in
theorem subRightInc (ey B D : Int) (h : 1 ≤ ey) (hd : 64 ≤ D) :
    1 - B - (64 - 1) ≤ ey - B - (64 - 1) + (D - (32 + 0)) := by omega

omit inst in
theorem unsignedZero5 : Runtime.Unsigned (0 : Runtime.Bits 5) = 0 := rfl

omit inst in
theorem two64 : ((2 ^ Int.toNat 64 : Nat) : Int) = 18446744073709551616 := by decide

omit inst in
theorem unsignedLt (v : Runtime.Bits 64) : Runtime.Unsigned v < 18446744073709551616 := by
  have h1 : v.toNat < 18446744073709551616 := Nat.lt_of_lt_of_eq v.isLt (by decide)
  simp only [unsigned_eq]
  omega

omit inst in
open X86.Runtime.Syntax in
theorem incFact (r D : Int) (b : Bool)
    (h : (decide (2 * r > D) ||| (2 * r == D) &&& b) = true) : D ≤ 2 * r := by
  by_cases h1 : 2 * r > D
  · omega
  · by_cases h2 : 2 * r = D
    · omega
    · exfalso
      have e1 : decide (2 * r > D) = false := decide_eq_false h1
      have e2 : (2 * r == D) = false := by simp [h2]
      rw [e1,e2] at h
      cases b <;> revert h <;> decide

omit inst in
theorem magA (MX MY X Y S Q : Int) (hMX : 0 ≤ MX) (hMY : 0 < MY)
    (hMY64 : MY < 18446744073709551616) (hq : 0 ≤ X - Y - S)
    (hQ : Q = (MX * ((2 ^ (X - Y - S).toNat : Nat) : Int)).tdiv (MY * 1) ∨
      (Q = (MX * ((2 ^ (X - Y - S).toNat : Nat) : Int)).tdiv (MY * 1) + 1 ∧
        MY * 1 ≤ 2 * (MX * ((2 ^ (X - Y - S).toNat : Nat) : Int)).tmod (MY * 1))) :
    (if decide (MX * ((2 ^ (X - (if decide (X < Y + S) = true then X else Y + S)).toNat : Nat) : Int) <
        MY * Q * ((2 ^ (Y + S - (if decide (X < Y + S) = true then X else Y + S)).toNat : Nat) : Int)) = true
      then MY * Q * ((2 ^ (Y + S - (if decide (X < Y + S) = true then X else Y + S)).toNat : Nat) : Int) -
        MX * ((2 ^ (X - (if decide (X < Y + S) = true then X else Y + S)).toNat : Nat) : Int)
      else MX * ((2 ^ (X - (if decide (X < Y + S) = true then X else Y + S)).toNat : Nat) : Int) -
        MY * Q * ((2 ^ (Y + S - (if decide (X < Y + S) = true then X else Y + S)).toNat : Nat) : Int)) <
      ((2 ^ Int.toNat 64 : Nat) : Int) := by
  have hn : ¬ X < Y + S := by omega
  have hmin : (if decide (X < Y + S) = true then X else Y + S) = Y + S := by
    simp [hn]
  have e1 : X - (Y + S) = X - Y - S := by omega
  rw [hmin,e1,Int.sub_self,two64]
  simp only [Int.toNat_zero,Nat.pow_zero,Int.natCast_one,Int.mul_one] at hQ ⊢
  have hP := pow2_pos (X - Y - S).toNat
  have hN : 0 ≤ MX * ((2 ^ (X - Y - S).toNat : Nat) : Int) := Int.mul_nonneg hMX (by omega)
  rcases hQ with rfl | ⟨rfl,hinc⟩
  · obtain ⟨h1,h2,h3⟩ := remTrunc _ MY hN hMY
    split <;> omega
  · obtain ⟨h1,h2,h3,h4⟩ := remInc _ MY hN hMY hinc
    split <;> omega

omit inst in
theorem magB (MX MY X Y S Q : Int) (hMX : 0 ≤ MX) (hMY : 0 < MY)
    (hMX64 : MX < 18446744073709551616) (hq : ¬ 0 ≤ X - Y - S)
    (hQ : Q = (MX * 1).tdiv (MY * ((2 ^ (-(X - Y - S)).toNat : Nat) : Int)) ∨
      (Q = (MX * 1).tdiv (MY * ((2 ^ (-(X - Y - S)).toNat : Nat) : Int)) + 1 ∧
        MY * ((2 ^ (-(X - Y - S)).toNat : Nat) : Int) ≤
          2 * (MX * 1).tmod (MY * ((2 ^ (-(X - Y - S)).toNat : Nat) : Int)))) :
    (if decide (MX * ((2 ^ (X - (if decide (X < Y + S) = true then X else Y + S)).toNat : Nat) : Int) <
        MY * Q * ((2 ^ (Y + S - (if decide (X < Y + S) = true then X else Y + S)).toNat : Nat) : Int)) = true
      then MY * Q * ((2 ^ (Y + S - (if decide (X < Y + S) = true then X else Y + S)).toNat : Nat) : Int) -
        MX * ((2 ^ (X - (if decide (X < Y + S) = true then X else Y + S)).toNat : Nat) : Int)
      else MX * ((2 ^ (X - (if decide (X < Y + S) = true then X else Y + S)).toNat : Nat) : Int) -
        MY * Q * ((2 ^ (Y + S - (if decide (X < Y + S) = true then X else Y + S)).toNat : Nat) : Int)) <
      ((2 ^ Int.toNat 64 : Nat) : Int) := by
  have hl : X < Y + S := by omega
  have hmin : (if decide (X < Y + S) = true then X else Y + S) = X := by
    simp [hl]
  have e2 : -(X - Y - S) = Y + S - X := by omega
  rw [hmin,Int.sub_self,two64]
  rw [e2] at hQ
  simp only [Int.toNat_zero,Nat.pow_zero,Int.natCast_one,Int.mul_one] at hQ ⊢
  have hP := pow2_pos (Y + S - X).toNat
  have hD : 0 < MY * ((2 ^ (Y + S - X).toNat : Nat) : Int) := Int.mul_pos hMY hP
  have comm : ∀ q : Int, MY * q * ((2 ^ (Y + S - X).toNat : Nat) : Int) =
      MY * ((2 ^ (Y + S - X).toNat : Nat) : Int) * q := fun q => Int.mul_right_comm _ _ _
  rw [comm]
  rcases hQ with rfl | ⟨rfl,hinc⟩
  · obtain ⟨h1,h2,h3⟩ := remTrunc MX _ hMX hD
    split <;> omega
  · obtain ⟨h1,h2,h3,h4⟩ := remInc MX _ hMX hD hinc
    split <;> omega

omit inst in
theorem zeroEq (sgn : Runtime.Bit) :
    FP87.Zero sgn = .ok (F80_Type.setSign 0 sgn) := rfl

omit inst in
theorem Uniform.powIte {β : Type} (q : Int) {k : Int → Action β}
    (hpos : 0 ≤ q → Uniform (k ((2 ^ q.toNat : Nat) : Int)))
    (hneg : ¬ 0 ≤ q → Uniform (k 1)) :
    Uniform ((if decide (q ≥ 0) = true then (liftM ((2 : Int) ** q) : Action Int)
      else pure (1 : Int)) >>= k : Action β) := by
  refine Fx.X87Even.iteBind _ (fun h => ?_) (fun h => ?_)
  · have hq : 0 ≤ q := of_decide_eq_true h
    exact Uniform.expBind q hq (hpos hq)
  · have hq : ¬ 0 ≤ q := fun hq => h (decide_eq_true hq)
    exact Fx.X87Even.pureBind (hneg hq)

omit inst in
theorem Uniform.powIteNeg {β : Type} (q : Int) {k : Int → Action β}
    (hpos : 0 ≤ q → Uniform (k 1))
    (hneg : ¬ 0 ≤ q → Uniform (k ((2 ^ (-q).toNat : Nat) : Int))) :
    Uniform ((if decide (q ≥ 0) = true then pure (1 : Int)
      else (liftM ((2 : Int) ** (-q)) : Action Int)) >>= k : Action β) := by
  refine Fx.X87Even.iteBind _ (fun h => ?_) (fun h => ?_)
  · exact Fx.X87Even.pureBind (hpos (of_decide_eq_true h))
  · have hq : ¬ 0 ≤ q := fun hq => h (decide_eq_true hq)
    exact Uniform.expBind (-q) (by omega) (hneg hq)

theorem Uniform.remainder (hf : ReductionFixed inst) (x y : F80_Type) (nearest : Bool)
    (hx : fp87Class x = .FP87_Class_Normal ∨ fp87Class x = .FP87_Class_Denormal)
    (hy : fp87Class y = .FP87_Class_Normal ∨ fp87Class y = .FP87_Class_Denormal) :
    Uniform (Emulate_FP87_Remainder x y nearest : Action _) := by
  have hbx : ((fp87Class x == .FP87_Class_Normal) || (fp87Class x == .FP87_Class_Denormal)) = true := by
    rcases hx with h | h <;> rw [h] <;> rfl
  have hby : ((fp87Class y == .FP87_Class_Normal) || (fp87Class y == .FP87_Class_Denormal)) = true := by
    rcases hy with h | h <;> rw [h] <;> rfl
  have hmx : 0 < Runtime.Unsigned (F80_Type.Mantissa x) := Fx.X87Even.nonzero x hx
  have hmy : 0 < Runtime.Unsigned (F80_Type.Mantissa y) := Fx.X87Even.nonzero y hy
  unfold Emulate_FP87_Remainder FP87_Control.UM
  simp only [classify_eq,liftM_ok,liftM_okExc,pure_bind,hbx,hby,fpOne,rememberLength,clz64,
    reduction_eq hf,unsignedZero5]
  repeat' first
  | with_reducible refine Uniform.clzBind _ ?_
  | (with_reducible refine Uniform.isZeroBind _ (by decide) ?_)
  | with_reducible refine Fx.X87Even.assocBind ?_
  | with_reducible refine Fx.X87Even.pureBind ?_
  | (with_reducible refine Uniform.powIte _ (fun _ => ?_) (fun _ => ?_))
  | ((with_reducible refine Uniform.powIteNeg _ (fun _ => ?_) (fun _ => ?_)) <;>
     try contradiction)
  | ((with_reducible refine Uniform.expBind _ ?_ ?_)
     first
     | with_reducible exact minLeft _ _
     | with_reducible exact minRight _ _
     | with_reducible exact clzExp _
     | with_reducible exact (show (0 : Int) ≤ 64 by decide)
     | ((with_reducible refine minSub _ _ _ ?_ ?_) <;>
        try first
        | exact subLeft _ _ (oneLe _)
        | exact subRightZero _ _ (oneLe _)
        | exact subRightInc _ _ _ (oneLe _) (of_decide_eq_true ‹_›)))
  | ((with_reducible refine Uniform.tdivBind _ _ ?_ ?_)
     first | decide | exact mul_pow_ne _ hmy _ | exact mul_one_ne _ hmy)
  | ((with_reducible refine Uniform.tmodBind _ _ ?_ ?_)
     first | decide | exact mul_pow_ne _ hmy _ | exact mul_one_ne _ hmy)
  | with_reducible refine Fx.X87Even.iteBind _ (fun _ => ?_) (fun _ => ?_)
  | (with_reducible refine Uniform.getThen _ (fun _ _ => ?_) (fun _ => ?_)); rfl
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.assertOk rfl
  | with_reducible exact Uniform.zeroOk (by decide)
  | with_reducible exact Uniform.unspecified _ (by decide)
  | with_reducible exact Uniform.lift (stdIsZero_eq_ok _ (by decide))
  | with_reducible exact Uniform.reqLowInt _ (by decide) (by decide)
  | with_reducible exact Uniform.lift (zeroEq _)
  | ((with_reducible refine Uniform.assertOk (decide_eq_true ?_))
     first
     | exact magA _ _ _ _ _ _ (Int.le_of_lt hmx) hmy (unsignedLt _) ‹_› (Or.inl rfl)
     | exact magA _ _ _ _ _ _ (Int.le_of_lt hmx) hmy (unsignedLt _) ‹_›
         (Or.inr ⟨rfl,incFact _ _ _ ‹_›⟩)
     | exact magB _ _ _ _ _ _ (Int.le_of_lt hmx) hmy (unsignedLt _) ‹_› (Or.inl rfl)
     | exact magB _ _ _ _ _ _ (Int.le_of_lt hmx) hmy (unsignedLt _) ‹_›
         (Or.inr ⟨rfl,incFact _ _ _ ‹_›⟩))
  | dsimp only

end Kernel.Proofs.Direct.UserInstr.X87Odd
