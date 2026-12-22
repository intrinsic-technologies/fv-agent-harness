import Kernel.Proofs.UserInstrX87EvenUniform

namespace Kernel.Proofs.Direct.UserInstr.Fx.X87Even
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

section NaNs
open X86.Runtime X86Proofs.FloatTotal

def isNaN (x : F80_Type) : Prop :=
  fp87Class x = .FP87_Class_QNaN ∨ fp87Class x = .FP87_Class_SNaN

def nanResult (x y : F80_Type) : F80_Type :=
  if F80_Type.Mantissa x == F80_Type.Mantissa y then
    F80_Type.setSign x (F80_Type.Sign x &&& F80_Type.Sign y)
  else if decide (Unsigned (F80_Type.Mantissa x) > Unsigned (F80_Type.Mantissa y)) then x else y

theorem nanResult_eq (x y : F80_Type) (hx : isNaN x) (hy : isNaN y) :
    FP87.Get_NAN_Result x y = .ok (nanResult x y) := by
  have h (z : F80_Type) (hz : isNaN z) :
      ((fp87Class z == .FP87_Class_QNaN) || (fp87Class z == .FP87_Class_SNaN)) = true := by
    rcases hz with he | he <;> rw [he] <;> rfl
  simp only [FP87.Get_NAN_Result, classify_eq, ok_bind, pure_bind, assert_of_true (h x hx),
    assert_of_true (h y hy), pure_ite]
  rfl

theorem class_setSign (x : F80_Type) (s : Runtime.Bit) :
    fp87Class (F80_Type.setSign x s) = fp87Class x := by
  have low (i w : Nat) (h : i + w ≤ 79) :
      (F80_Type.setSign x s).extractLsb' i w = x.extractLsb' i w := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', F80_Type.setSign,
      getLsbD_setSlice _ _ _ _ _ (by omega), ite_eq_right (by omega)]
  simp (disch := decide) only [fp87Class, low]

theorem nanResult_class (x y : F80_Type) (c : FP87_Class_Type)
    (hx : fp87Class x = c) (hy : fp87Class y = c) : fp87Class (nanResult x y) = c := by
  unfold nanResult
  split
  · exact (class_setSign _ _).trans hx
  · split <;> assumption

theorem quietNaN_eq (x : F80_Type) (hx : isNaN x) :
    FP87.Quietize_NaN x = .ok (F80_Type.setMantissa x
      (F80_Type.Mantissa x ||| (0x4000000000000000 : Bits 64))) := by
  have h : ((fp87Class x == .FP87_Class_SNaN) || (fp87Class x == .FP87_Class_QNaN)) = true := by
    rcases hx with he | he <;> rw [he] <;> rfl
  simp only [FP87.Quietize_NaN, classify_eq, ok_bind, pure_bind, assert_of_true h]
  rfl

end NaNs

theorem nonzero (v : F80_Type)
    (hv : fp87Class v = .FP87_Class_Normal ∨ fp87Class v = .FP87_Class_Denormal) :
    0 < Runtime.Unsigned (F80_Type.Mantissa v) := by
  have nz : F80_Type.Mantissa v ≠ 0 := by
    rw [f80Mantissa_eq]
    intro h
    have hj : v.extractLsb' 63 1 = 0 := by
      rw [← show (v.extractLsb' 0 64).extractLsb' 63 1 = v.extractLsb' 63 1 by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_extractLsb'], h]
      rfl
    have hf : v.extractLsb' 0 63 = 0 := by
      rw [← show (v.extractLsb' 0 64).extractLsb' 0 63 = v.extractLsb' 0 63 by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_extractLsb'], h]
      rfl
    simp only [fp87Class, hj, hf] at hv
    by_cases e : v.extractLsb' 64 15 = 32767#15 <;> by_cases z : v.extractLsb' 64 15 = 0#15 <;>
      simp [e,z] at hv
  have ne : (F80_Type.Mantissa v).toNat ≠ 0 := fun e => nz (BitVec.eq_of_toNat_eq e)
  simp only [Runtime.Unsigned]
  omega

macro "x87_arith" : tactic => `(tactic| first
  | omega
  | assumption
  | (simp only [decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true, ge_iff_le,
      Int.not_le, Bool.not_eq_false] at *; omega))

macro "x87_nan" : tactic => `(tactic| first
  | exact Or.inl (by assumption)
  | exact Or.inr (by assumption)
  | exact Or.inr (Kernel.Proofs.Direct.UserInstr.Fx.X87Even.nanResult_class _ _ _
      (by assumption) (by assumption))
  | exact Or.inl (Kernel.Proofs.Direct.UserInstr.Fx.X87Even.nanResult_class _ _ _
      (by assumption) (by assumption)))

syntax "x87_ok_rule" : tactic
macro_rules | `(tactic| x87_ok_rule) => `(tactic| fail "x87: no value rule")

open Lean Meta Elab Tactic in
elab "x87_ok" : tactic => withMainContext do
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  let e := (tgt.appFn!.appArg!).consumeMData
  let h := e.getAppFn.constName?.getD .anonymous
  let run (t : TSyntax `tactic) : TacticM Unit := evalTactic t
  if h == ``X86.Helpers.FP87.Classify then
    run (← `(tactic| exact X86Proofs.classify_eq _))
  else if h == ``X86.Helpers.Bit then
    run (← `(tactic| exact Kernel.Proofs.Direct.UserInstr.Fx.X87Even.bitOk _))
  else if h == ``X86.Helpers.Std.Integer.Exp then
    run (← `(tactic| exact X86Proofs.stdExp_two_eq_ok _ (by x87_arith)))
  else if h == ``X86.Helpers.Emulate_Round_Rational then
    run (← `(tactic| exact Kernel.Proofs.Direct.UserInstr.Fx.Arith.rational_eq _ _ _ _ _ (by x87_arith)))
  else if h == ``X86.Helpers.Std.Bits.Count_Leading_Zero_Bits then
    run (← `(tactic| exact Kernel.Proofs.Direct.UserInstr.Fx.Arith.leading_ok (by decide) _))
  else if h == ``X86.Helpers.Std.Bits.Is_Zero then
    run (← `(tactic| exact X86Proofs.stdIsZero_eq_ok _ (by decide)))
  else if h == ``X86.Helpers.Emulate_FP87_ExactSum then
    run (← `(tactic|
      exact (Classical.choose_spec (Kernel.Proofs.Direct.UserInstr.Fx.Arith.exactSum _ _ _)).1))
  else if h == ``X86.Helpers.FP87.Get_NAN_Result then
    run (← `(tactic| exact Kernel.Proofs.Direct.UserInstr.Fx.X87Even.nanResult_eq _ _ (by x87_nan) (by x87_nan)))
  else if h == ``X86.Helpers.FP87.Quietize_NaN then
    run (← `(tactic| exact Kernel.Proofs.Direct.UserInstr.Fx.X87Even.quietNaN_eq _ (by x87_nan)))
  else if h == ``X86.Runtime.remember then
    run (← `(tactic| exact Kernel.Proofs.Direct.UserInstr.Fx.X87Even.rememberOk (by rfl)))
  else
    run (← `(tactic| first | x87_ok_rule | rfl))

macro "x87_side" : tactic => `(tactic| first
  | rfl
  | (with_unfolding_all decide)
  | x87_arith
  | (simp [*]; done)
  | (simp_all; done))

macro "x87_pos" : tactic => `(tactic| first
  | with_unfolding_all decide
  | rfl
  | (simp only [X86.Runtime.InitializedBits.writeSlice, X86.Runtime.InitializedBits.ofValue] <;>
      with_unfolding_all decide))

macro "x87_absurd" : tactic => `(tactic| first
  | (rename_i h; exact h rfl)
  | (simp_all; done)
  | omega
  | contradiction)

macro "x87_cls" : tactic => `(tactic| first
  | (simp [*]; done)
  | decide
  | (simp_all; done))

syntax "x87_bind_rule " ident : tactic
syntax "x87_leaf_rule " ident : tactic

open Lean Meta in
def x87ReduceHead (e : Expr) : MetaM (Option Expr) := do
  if e.isLet then return some (e.letBody!.instantiate1 e.letValue!)
  if e.isAppOf ``letFun && e.getAppNumArgs ≥ 4 then
    let args := e.getAppArgs
    return some (mkAppN (mkApp args[3]! args[2]!).headBeta (args.extract 4 args.size))
  if e.getAppFn.isLambda then return some e.headBeta
  if e.isMData then return some e.consumeMData
  if ← isMatcherApp e then
    match ← reduceMatcher? e with
    | .reduced e' => return some e'
    | _ => return none
  return none

def x87ReadHead (n : Lean.Name) : Bool :=
  let s := n.toString
  (s.startsWith "X86.FP87_Control." || s.startsWith "X86.FP87_Status.") &&
    !((s.splitOn ".set").length > 1)

open Lean Meta Elab Tactic in
elab "x87_step" : tactic => withMainContext do
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  unless tgt.isAppOf ``Kernel.Proofs.Direct.UserInstr.Fx.Uniform do
    evalTactic (← `(tactic| x87_side))
    return
  let m := tgt.appArg!
  let run (t : TSyntax `tactic) : TacticM Unit := evalTactic t
  let replace (m' : Expr) : TacticM Unit := do
    replaceMainGoal [← (← getMainGoal).replaceTargetDefEq (mkApp tgt.appFn! m')]
  if let some m' ← x87ReduceHead m then
    replace m'
    return
  let head := m.getAppFn.constName?.getD .anonymous
  let hs := head.toString
  if head == ``Bind.bind then
    let args := m.getAppArgs
    let first := args[args.size - 2]!
    if let some f' ← x87ReduceHead first then
      replace (mkAppN m.getAppFn (args.set! (args.size - 2) f'))
      return
    let fh := first.getAppFn.constName?.getD .anonymous
    let fs := fh.toString
    if fh == ``Bind.bind then
      run (← `(tactic| refine Kernel.Proofs.Direct.UserInstr.Fx.X87Even.assocBind ?_))
    else if fh == ``Pure.pure then
      run (← `(tactic| refine Kernel.Proofs.Direct.UserInstr.Fx.X87Even.pureBind ?_))
    else if fh == ``ite then
      run (← `(tactic| first
        | refine Kernel.Proofs.Direct.UserInstr.Fx.X87Even.iteBindPos (by x87_pos) ?_
        | refine Kernel.Proofs.Direct.UserInstr.Fx.X87Even.iteBindNeg (by with_unfolding_all decide) ?_
        | refine Kernel.Proofs.Direct.UserInstr.Fx.X87Even.iteBind _ (fun _ => ?_) (fun _ => ?_)))
    else if fh == ``dite then
      run (← `(tactic|
        refine Kernel.Proofs.Direct.UserInstr.Fx.X87Even.diteBind _ (fun _ => ?_) (fun _ => ?_)))
    else if (fs.endsWith "liftM" || fs.endsWith "monadLift") &&
        first.appArg!.getAppFn.constName? == some ``X86.Helpers.Emulate_FP87_ExactSum then
      run (← `(tactic| refine Kernel.Proofs.Direct.UserInstr.Fx.X87Even.liftExBind
        ((Kernel.Proofs.Direct.UserInstr.Fx.Arith.exactSum _ _ _).imp (fun _ h => h.1)) (fun _ => ?_)))
    else if fs.endsWith "liftM" || fs.endsWith "monadLift" then
      run (← `(tactic| refine Kernel.Proofs.Direct.UserInstr.Fx.X87Even.liftBind (by x87_ok) ?_))
    else if fh == ``X86.Runtime.assert then
      run (← `(tactic| refine Kernel.Proofs.Direct.UserInstr.Fx.X87Even.assertBind (by x87_side) ?_))
    else if fh == ``X86.Helpers.Unimplemented_Feature then
      run (← `(tactic| exact Kernel.Proofs.Direct.UserInstr.Fx.X87Even.precisionGapBind))
    else if fh == ``X86.UNSPECIFIED then
      run (← `(tactic| refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
        (Kernel.Proofs.Direct.UserInstr.Fx.Uniform.unspecified _ (by decide)) (fun _ => ?_)))
    else if fh == ``MonadState.get || fh == ``MonadStateOf.get || fh == ``getThe then
      run (← `(tactic| refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.getThen _ (fun _ _ => rfl)
        (fun _ => ?_)))
    else if x87ReadHead fh then
      run (← `(tactic| refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
        (Kernel.Proofs.Direct.UserInstr.Fx.X87Even.readLeaf (fun _ => rfl) (fun _ _ => rfl))
        (fun _ => ?_)))
    else if ← isMatcherApp first then
      run (← `(tactic| split))
    else if first.getAppFn.isProj || fs.endsWith "throw" || fs.endsWith "throwThe" then
      run (← `(tactic| (exfalso; x87_absurd)))
    else if fh == .anonymous then
      throwError "x87_step: no rule for {first}"
    else
      run (← `(tactic| first | x87_bind_rule $(mkIdent fh) | unfold $(mkIdent fh):ident))
  else if head == ``Pure.pure then
    run (← `(tactic| exact Kernel.Proofs.Direct.UserInstr.Fx.Uniform.pure _))
  else if head == ``ite then
    run (← `(tactic| first
      | refine Kernel.Proofs.Direct.UserInstr.Fx.X87Even.itePos (by x87_pos) ?_
      | refine Kernel.Proofs.Direct.UserInstr.Fx.X87Even.iteNeg (by with_unfolding_all decide) ?_
      | refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.ite _ (fun _ => ?_) (fun _ => ?_)))
  else if head == ``dite then
    run (← `(tactic| refine Kernel.Proofs.Direct.UserInstr.Fx.X87Even.dite' _ (fun _ => ?_) (fun _ => ?_)))
  else if hs.endsWith "liftM" || hs.endsWith "monadLift" then
    run (← `(tactic| exact Kernel.Proofs.Direct.UserInstr.Fx.X87Even.liftLeaf (by x87_ok)))
  else if head == ``X86.Runtime.assert then
    run (← `(tactic| exact Kernel.Proofs.Direct.UserInstr.Fx.X87Even.assertLeaf (by x87_side)))
  else if head == ``X86.Helpers.Unimplemented_Feature then
    run (← `(tactic| exact Kernel.Proofs.Direct.UserInstr.Fx.X87Even.precisionGap))
  else if head == ``X86.UNSPECIFIED then
    run (← `(tactic| exact Kernel.Proofs.Direct.UserInstr.Fx.Uniform.unspecified _ (by decide)))
  else if x87ReadHead head then
    run (← `(tactic| exact Kernel.Proofs.Direct.UserInstr.Fx.X87Even.readLeaf (fun _ => rfl) (fun _ _ => rfl)))
  else if ← isMatcherApp m then
    run (← `(tactic| split))
  else if m.getAppFn.isProj || hs.endsWith "throw" || hs.endsWith "throwThe" then
    run (← `(tactic| (exfalso; x87_absurd)))
  else if head == .anonymous then
    throwError "x87_step: no rule for {m}"
  else
    run (← `(tactic| first | x87_leaf_rule $(mkIdent head) | unfold $(mkIdent head):ident))

macro "x87_run" : tactic => `(tactic| repeat' x87_step)

end Kernel.Proofs.Direct.UserInstr.Fx.X87Even
