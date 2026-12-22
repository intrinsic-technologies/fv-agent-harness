import Kernel.Proofs.UserInstrFloatCompareLanes

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec X86.Runtime
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false
set_option linter.unusedSimpArgs false

open X86.Instructions.Operations

theorem Uniform.faFtz [Bindings] (size : Int) (h : (size == 16) = false) :
    Uniform (FP.Get_FTZ size) :=
  Uniform.read (getFTZ_run size h) (fun _ _ => rfl)

theorem Uniform.faUm : Uniform MXCSR.UM :=
  Uniform.read mxcsrUM_run (fun _ _ => rfl)

theorem Uniform.faArith (N : Int) (hN : N = 32 ∨ N = 64) (op : «FP::Arithmetic_Op_Type»)
    (x y : Bits N) (daz : Bool) (rm : Rounding_Mode) (ftz mu : Bool) :
    Uniform (FP.Arithmetic (N := N) op x y daz rm ftz mu) := by
  intro s _
  have ok : LaneOk (mxRun (FP.Arithmetic (N := N) op x y daz rm ftz mu) s.MXCSR) := by
    rcases hN with rfl | rfl
    · exact (FloatTotal.arithmetic .single op x y daz rm ftz mu _).lane
    · exact (FloatTotal.arithmetic .double op x y daz rm ftz mu _).lane
  obtain ⟨v, hv⟩ := ok
  refine ⟨_,_,.done v (.refl s),?_⟩
  intro z
  rw [(fpArith_runs N hN op x y daz rm ftz mu).run_eq]
  exact congrArg (fun r => (r, overlay s z)) hv

theorem Uniform.faSqrt (N : Int) (hN : N = 32 ∨ N = 64) (x : Bits N) (daz : Bool)
    (rm : Rounding_Mode) (ftz : Bool) : Uniform (FP.Sqrt (N := N) x daz rm ftz) := by
  intro s _
  have ok : LaneOk (mxRun (FP.Sqrt (N := N) x daz rm ftz) s.MXCSR) := by
    rcases hN with rfl | rfl
    · exact (FloatTotal.sqrt_lane .single x daz rm ftz _).lane
    · exact (FloatTotal.sqrt_lane .double x daz rm ftz _).lane
  obtain ⟨v, hv⟩ := ok
  refine ⟨_,_,.done v (.refl s),?_⟩
  intro z
  rw [(fpSqrt_runs N hN x daz rm ftz).run_eq]
  exact congrArg (fun r => (r, overlay s z)) hv

local macro "fa_steps" : tactic => `(tactic| (
  repeat' first
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.fcDaz _ (by decide)
  | with_reducible exact Uniform.faFtz _ (by decide)
  | with_reducible exact Uniform.faUm
  | with_reducible exact Kernel.Proofs.Direct.UserInstr.FxMove.masks
  | with_reducible exact Kernel.Proofs.Direct.UserInstr.FxMove.rounding
  | with_reducible exact Uniform.lift (decodeRoundingMode_eq _)
  | with_reducible exact Uniform.faArith _ (by decide) _ _ _ _ _ _ _
  | with_reducible exact Uniform.faSqrt _ (by decide) _ _ _ _
  | with_reducible exact Uniform.check _ _
  | (with_reducible refine Uniform.fcLanes _ _ _ ?_
     intro i h₀ h₁ acc
     simp (disch := first | decide | (apply decide_eq_true; omega) | omega) only
       [assert_of_true, requireSliceElement_bitVec_eq_pure,
         requireAssignSliceElement_bitVec_eq_pure, pure_bind])
  ))

theorem Uniform.faADDP [Bindings] (e : Int) (he : e = 32 ∨ e = 64) (a b : Bits 128)
    (c : Instruction_Context) (md : Bits 2) : Uniform (ADDPf e 128 a b c md) := by
  rcases he with rfl | rfl <;>
    unfold ADDPf <;>
    simp (disch := decide) only [assert_of_true, stdPositiveDivide_eq_pure, stdZero_eq_pure,
      pure_bind] <;>
    fa_steps

theorem Uniform.faADDS [Bindings] (e : Int) (he : e = 32 ∨ e = 64) (a : Bits 128) (b : Bits e)
    (c : Instruction_Context) (md : Bits 2) : Uniform (ADDSf e 128 a b c md) := by
  rcases he with rfl | rfl <;>
    unfold ADDSf <;>
    simp (disch := first | decide | omega) only [assert_of_true, stdZero_eq_pure,
      requireSliceLow_bitVec_eq_pure, pure_bind] <;>
    fa_steps

theorem Uniform.faSUBP [Bindings] (e : Int) (he : e = 32 ∨ e = 64) (a b : Bits 128)
    (c : Instruction_Context) (md : Bits 2) : Uniform (SUBPf e 128 a b c md) := by
  rcases he with rfl | rfl <;>
    unfold SUBPf <;>
    simp (disch := decide) only [assert_of_true, stdPositiveDivide_eq_pure, stdZero_eq_pure,
      pure_bind] <;>
    fa_steps

theorem Uniform.faSUBS [Bindings] (e : Int) (he : e = 32 ∨ e = 64) (a : Bits 128) (b : Bits e)
    (c : Instruction_Context) (md : Bits 2) : Uniform (SUBSf e 128 a b c md) := by
  rcases he with rfl | rfl <;>
    unfold SUBSf <;>
    simp (disch := first | decide | omega) only [assert_of_true, stdZero_eq_pure,
      requireSliceLow_bitVec_eq_pure, pure_bind] <;>
    fa_steps

theorem Uniform.faMULP [Bindings] (e : Int) (he : e = 32 ∨ e = 64) (a b : Bits 128)
    (c : Instruction_Context) (md : Bits 2) : Uniform (MULPf e 128 a b c md) := by
  rcases he with rfl | rfl <;>
    unfold MULPf <;>
    simp (disch := decide) only [assert_of_true, stdPositiveDivide_eq_pure, stdZero_eq_pure,
      pure_bind] <;>
    fa_steps

theorem Uniform.faMULS [Bindings] (e : Int) (he : e = 32 ∨ e = 64) (a : Bits 128) (b : Bits e)
    (c : Instruction_Context) (md : Bits 2) : Uniform (MULSf e 128 a b c md) := by
  rcases he with rfl | rfl <;>
    unfold MULSf <;>
    simp (disch := first | decide | omega) only [assert_of_true, stdZero_eq_pure,
      requireSliceLow_bitVec_eq_pure, pure_bind] <;>
    fa_steps

theorem Uniform.faDIVP [Bindings] (e : Int) (he : e = 32 ∨ e = 64) (a b : Bits 128)
    (c : Instruction_Context) (md : Bits 2) : Uniform (DIVPf e 128 a b c md) := by
  rcases he with rfl | rfl <;>
    unfold DIVPf <;>
    simp (disch := decide) only [assert_of_true, stdPositiveDivide_eq_pure, stdZero_eq_pure,
      pure_bind] <;>
    fa_steps

theorem Uniform.faDIVS [Bindings] (e : Int) (he : e = 32 ∨ e = 64) (a : Bits 128) (b : Bits e)
    (c : Instruction_Context) (md : Bits 2) : Uniform (DIVSf e 128 a b c md) := by
  rcases he with rfl | rfl <;>
    unfold DIVSf <;>
    simp (disch := first | decide | omega) only [assert_of_true, stdZero_eq_pure,
      requireSliceLow_bitVec_eq_pure, pure_bind] <;>
    fa_steps

theorem Uniform.faSQRTP [Bindings] (e : Int) (he : e = 32 ∨ e = 64) (a : Bits 128)
    (c : Instruction_Context) (md : Bits 2) : Uniform (SQRTPf e 128 a c md) := by
  rcases he with rfl | rfl <;>
    unfold SQRTPf <;>
    simp (disch := decide) only [assert_of_true, stdPositiveDivide_eq_pure, stdZero_eq_pure,
      pure_bind] <;>
    fa_steps

theorem Uniform.faSQRTS [Bindings] (e : Int) (he : e = 32 ∨ e = 64) (a : Bits 128) (b : Bits e)
    (c : Instruction_Context) (md : Bits 2) : Uniform (SQRTSf e 128 a b c md) := by
  rcases he with rfl | rfl <;>
    unfold SQRTSf <;>
    simp (disch := first | decide | omega) only [assert_of_true, stdZero_eq_pure,
      requireSliceLow_bitVec_eq_pure, pure_bind] <;>
    fa_steps

end Kernel.Proofs.Direct.UserInstr.Fx
