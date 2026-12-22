import Kernel.Proofs.UserInstrX87OddD9Register
import Kernel.Proofs.UserInstrX87OddD9Binary
import Kernel.Proofs.UserInstrX87EvenUniform
import X86Proofs.Core.FloatTotal.State

namespace Kernel.Proofs.Direct.UserInstr.X87Odd.SqrtTotal
open X86Proofs X86Proofs.FloatTotal
open X86 X86.Machine X86.Helpers X86.Runtime
open scoped X86.Runtime.Syntax
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

private theorem loop_total (l : List Int) (body : Int → α → FloatTotal.Result (ForInStep α))
    (hb : ∀ i ∈ l, ∀ a, Total (body i a)) (a : α) : Total (forIn l a body) := by
  induction l generalizing a with
  | nil => exact ⟨_, rfl, trivial⟩
  | cons i l ih =>
    obtain ⟨v, hv, _⟩ := hb i (by simp) a
    rw [List.forIn_cons, hv]
    cases v with
    | done b => exact ⟨_, rfl, trivial⟩
    | yield b => exact ih (fun j hj => hb j (by simp [hj])) b

private theorem radical_loop (p n d root : Int) :
    Total (forIn (intRangeDown (p - 1) 0) root (fun bit root => do
      let v ← Std.Integer.Exp 2 bit
      let candidate := root + v
      if decide (candidate * candidate * d ≤ n) then pure (.yield candidate)
      else pure (.yield root))) := by
  apply loop_total
  intro i hi root
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  have hj' := List.mem_range.mp hj
  rw [stdExp_two_eq_ok _ (by omega), ok_bind]
  dsimp only
  split <;> exact ⟨_, rfl, trivial⟩

private def radical (p n d r : Int) : Int :=
  ((forIn (intRangeDown (p - 1) 0) r (fun bit root => do
    let v ← Std.Integer.Exp 2 bit
    let candidate := root + v
    if decide (candidate * candidate * d ≤ n) then pure (.yield candidate)
    else pure (.yield root))) : FloatTotal.Result Int).toOption.getD 0

private theorem radical_eq (p n d r : Int) :
    (forIn (intRangeDown (p - 1) 0) r (fun bit root => do
      let v ← Std.Integer.Exp 2 bit
      let candidate := root + v
      if decide (candidate * candidate * d ≤ n) then pure (.yield candidate)
      else pure (.yield root))) = (Except.ok (radical p n d r) : FloatTotal.Result _) := by
  obtain ⟨v, h, _⟩ := radical_loop p n d r
  unfold radical
  rw [h]; rfl

theorem sqrtRound {w : Int} (a : Bits w) (exp p : Int) (rc : Bits 2)
    (hw : 0 ≤ w) (hp : 1 ≤ p ∧ p ≤ 64) (ha : a ≠ 0) :
    Total (Round_Square_Root a exp p rc) := by
  have hcheck : inRange p 1 64 = true := by simp [inRange, hp.1, hp.2]
  obtain ⟨w, rfl⟩ := Int.eq_ofNat_of_zero_le hw
  have hzero : (a == 0) = false := by simpa using ha
  unfold Round_Square_Root
  simp only [stdIsZero_eq_ok a hw, hzero, ok_bind, assert_of_true hcheck,
    assert_of_true (c := decide (0 ≤ (w : Int))) (by simp),
    assert_of_true (c := !false) rfl, countLeadingZeroBits_run w a,
    stdTruncatedDivide_eq_pure _ 2 (by decide), stdTruncatedRemainder_eq_pure _ 2 (by decide),
    stdExp_two_eq_ok p (by omega), radical_eq, pure_bind]
  have scale (k : Int) : (if decide (k ≥ 0) then Std.Integer.Exp 2 k else pure 1) =
      (pure ((2 ^ k.toNat : Nat) : Int) : FloatTotal.Result Int) := by
    split <;> rename_i h
    · exact stdExp_two_eq_ok _ (by simpa using h)
    · simp [Int.toNat_of_nonpos (show k ≤ 0 by simp at h; omega)]
  simp only [scale, pure_bind, pure_ite]
  repeat' first
    | exact ⟨_, rfl, trivial⟩
    | split
    | rw [stdExp_two_eq_ok _ (by simp only [decide_eq_true_eq] at *; omega), ok_bind]

theorem rootOk {w : Int} (a : Bits w) (exp p : Int) (rc : Bits 2)
    (hw : 0 ≤ w) (hp : 1 ≤ p ∧ p ≤ 64) (ha : a ≠ 0) :
    ∃ v, Round_Square_Root a exp p rc = .ok v := by
  obtain ⟨v,hv,_⟩ := sqrtRound a exp p rc hw hp ha
  exact ⟨v,hv⟩

end Kernel.Proofs.Direct.UserInstr.X87Odd.SqrtTotal

namespace Kernel.Proofs.Direct.UserInstr.X87Odd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Fx
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

theorem Uniform.pcRead : Uniform (FP87_Control.PC : Action _) :=
  Uniform.read (v := fun s => Runtime.BitSlice.get s.FP87_Control 8 2) (fun _ => rfl)
    (fun _ _ => rfl)

theorem fpOne : (FP87.One 0 : Except (Runtime.Error Empty) F80_Type) =
    .ok (0x3fff8000000000000000#80) := rfl

theorem lengthOk (x : Runtime.Bits 64) :
    (Std.Bits.Length (size := 64) x : Except (Runtime.Error X86.Exception) Int) = .ok 64 := rfl

theorem rememberLength (x : Runtime.Bits 64) :
    Runtime.remember (Std.Bits.Length (size := 64) x : Except (Runtime.Error X86.Exception) Int) =
      .ok ⟨64,lengthOk x⟩ :=
  Fx.X87Even.rememberOk (lengthOk x)

theorem liftM_okExc {α : Type} (a : α) :
    (liftM (Except.ok a : Except (Runtime.Error X86.Exception) α) : Action α) = pure a := rfl

theorem sign_zero_of (v : Runtime.Bit) (h : (v == 1) = false) : (v == 0) = true := by
  revert v
  decide

theorem Uniform.emulateSqrt (x : F80_Type)
    (hc : fp87Class x = .FP87_Class_Normal ∨ fp87Class x = .FP87_Class_Denormal)
    (hn : (F80_Type.Sign x == 1) = false) : Uniform (Emulate_FSQRT x : Action _) := by
  have hb : ((fp87Class x == .FP87_Class_Normal) || (fp87Class x == .FP87_Class_Denormal)) = true := by
    rcases hc with h | h <;> rw [h] <;> rfl
  have hs := sign_zero_of _ hn
  have hnz : F80_Type.Mantissa x ≠ 0 := by
    have := Fx.X87Even.nonzero x hc
    intro h
    rw [h] at this
    exact absurd this (by decide)
  unfold Emulate_FSQRT
  simp only [classify_eq,liftM_ok,liftM_okExc,pure_bind,hb,hs,fpOne,rememberLength]
  repeat' first
  | exact Fx.X87Even.precisionGapBind
  | exact Fx.X87Even.precisionGap
  | with_reducible refine Fx.X87Even.iteBind _ (fun _ => ?_) (fun _ => ?_)
  | (simp only [pure_bind])
  | (with_reducible refine Uniform.getThen _ (fun _ _ => ?_) (fun _ => ?_)); rfl
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.assertOk rfl
  | with_reducible exact Uniform.zeroOk (by decide)
  | with_reducible exact Uniform.pcRead
  | with_reducible exact Uniform.read (fun s => fp87ControlRC_run s) (fun _ _ => rfl)
  | with_reducible exact Uniform.lift (stdIsZero_eq_ok _ (by decide))
  | with_reducible exact Uniform.reqLowInt _ (by decide) (by decide)
  | exact Uniform.liftOk ⟨_,Fx.X87Even.rememberOk rfl⟩
  | exact Uniform.liftOk (SqrtTotal.rootOk _ _ _ _ (by decide) (by decide) hnz)
  | exact Uniform.liftOk ⟨_,rfl⟩
  | dsimp only
  | split

theorem Uniform.sqrt (x : F80_Type) : Uniform (FP87.Sqrt x : Action _) := by
  unfold FP87.Sqrt
  simp only [classify_eq,liftM_ok,pure_bind]
  rcases hx : fp87Class x <;> cases hn : (F80_Type.Sign x == 1) <;>
    simp only [hn] <;>
    repeat' first
    | exact Uniform.emulateSqrt x (.inl hx) hn
    | exact Uniform.emulateSqrt x (.inr hx) hn
    | exact Uniform.liftOk (quietOk x (.inl hx))
    | (with_reducible refine Uniform.getThen _ (fun _ _ => ?_) (fun _ => ?_)); rfl
    | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
    | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
    | with_reducible exact Uniform.pure _
    | with_reducible exact Uniform.zeroOk (by decide)
    | with_reducible exact Uniform.readOf _ (by decide)
    | exact Uniform.liftOk ⟨_,rfl⟩
    | dsimp only
    | split

variable [inst : Bindings]

set_option hygiene false in
local macro "x87_rest" : tactic => `(tactic| (
  (try unfold FP87_Status.setSF)
  (try unfold FP87_Status.setC0)
  (try unfold FP87_Status.setC1)
  (try unfold FP87_Status.setC2)
  (try unfold FP87_Status.setC3)
  repeat' first
  | with_reducible exact Uniform.recordAny env _ _
  | with_reducible exact Uniform.sqrt _
  | (with_reducible refine Uniform.getThen _ (fun _ _ => ?_) (fun _ => ?_)); rfl
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.fswBit _ _
  | with_reducible exact Uniform.process _
  | with_reducible exact Uniform.unspecified 1 (by decide)
  | with_reducible exact Uniform.writeSTi 0 (by decide) _
  | with_reducible exact Uniform.empty 0 (by decide)
  | with_reducible exact Uniform.indefinite
  | with_reducible exact Uniform.unmasked _
  | with_reducible exact Uniform.zeroOk (by decide)
  | with_reducible exact Uniform.readOf _ (by decide)
  | exact Uniform.liftOk ⟨_,rfl⟩
  | dsimp only
  | split))

theorem Sets.fsqrt (env : Walk.PlatformControls inst) (ip : Addr) (c : Instruction_Context)
    (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) :
    Sets ip (Instructions.FSQRT ip c m r b op) := by
  unfold Instructions.FSQRT Instructions.Operations.FSQRT
  apply Sets.guard c
  refine Uniform.checkPending.thenSets (fun _ => ?_)
  refine (Uniform.readSTi 0 (by decide)).thenSets (fun _ => ?_)
  refine (Sets.next ip).thenUniform (fun _ => ?_)
  x87_rest

end Kernel.Proofs.Direct.UserInstr.X87Odd
