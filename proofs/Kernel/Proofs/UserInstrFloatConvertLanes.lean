import Kernel.Proofs.UserInstrFloatCompareLanes
import X86Proofs.Core.FloatTotal

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec X86.Runtime
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false

open X86.Instructions.Operations

theorem Uniform.fcvFtz [Bindings] (size : Int) (h : (size == 16) = false) :
    Uniform (FP.Get_FTZ size) :=
  Uniform.read (getFTZ_run size h) (fun _ _ => rfl)

theorem Uniform.fcvConvert (N M : Int) (h : N = 32 ∧ M = 64 ∨ N = 64 ∧ M = 32) (x : Bits N)
    (daz : Bool) (rm : Rounding_Mode) (ftz : Bool) :
    Uniform (FP.Convert (N := N) x M daz rm ftz) := by
  intro s _
  have ok : LaneOk (mxRun (FP.Convert (N := N) x M daz rm ftz) s.MXCSR) := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (FloatTotal.convert_lane .single .double x daz rm ftz _
        (fun u => FloatTotal.widen u rm ftz)).lane
    · exact (FloatTotal.convert_lane .double .single x daz rm ftz _
        (fun u => FloatTotal.narrow u rm ftz)).lane
  obtain ⟨v, hv⟩ := ok
  refine ⟨_,_,.done v (.refl s),?_⟩
  intro z
  rw [(fpConvert_runs N M h x daz rm ftz).run_eq]
  exact congrArg (fun r => (r, overlay s z)) hv

theorem Uniform.fcvFromInt (N M : Int) (hN : N = 32 ∨ N = 64) (hM : M = 32 ∨ M = 64)
    (x : Bits N) (rm : Rounding_Mode) :
    Uniform (FP.From_Int (source_size := N) x true M rm) := by
  intro s _
  have hw : N = 16 ∨ N = 32 ∨ N = 64 := by omega
  have ok : LaneOk (mxRun (FP.From_Int (source_size := N) x true M rm) s.MXCSR) := by
    rcases hM with rfl | rfl
    · exact (FloatTotal.from_int .single hw x rm _).lane
    · exact (FloatTotal.from_int .double hw x rm _).lane
  obtain ⟨v, hv⟩ := ok
  refine ⟨_,_,.done v (.refl s),?_⟩
  intro z
  rw [(fpFromInt_runs N M hN hM x rm).run_eq]
  exact congrArg (fun r => (r, overlay s z)) hv

local macro "fcv_steps" : tactic => `(tactic| (
  repeat' first
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.fcDaz _ (by decide)
  | with_reducible exact Uniform.fcvFtz _ (by decide)
  | with_reducible exact Kernel.Proofs.Direct.UserInstr.FxMove.masks
  | with_reducible exact Kernel.Proofs.Direct.UserInstr.FxMove.rounding
  | with_reducible exact Uniform.lift (decodeRoundingMode_eq _)
  | with_reducible exact Uniform.fcToInt _ _ (by decide) (by decide) _ _ _
  | with_reducible exact Uniform.fcvConvert _ _ (by decide) _ _ _ _
  | with_reducible exact Uniform.fcvFromInt _ _ (by decide) (by decide) _ _
  | with_reducible exact Kernel.Proofs.Direct.UserInstr.FxMove.prioritize _ _
  | with_reducible exact Uniform.check _ _
  | (with_reducible refine Uniform.fcLanes _ _ _ ?_
     intro i h₀ h₁ acc
     simp (disch := first | decide | (apply decide_eq_true; omega) | omega) only
       [assert_of_true, requireSliceElement_bitVec_eq_pure,
         requireAssignSliceElement_bitVec_eq_pure, pure_bind])
  ))

theorem Uniform.fcvPs2Pd [Bindings] (n : Int) (h : n = 64 ∨ n = 128) (a : Bits n) :
    Uniform (CVTPf2Pg 32 n 64 128 a) := by
  rcases h with rfl | rfl <;>
    unfold CVTPf2Pg <;>
    simp (disch := decide) only [assert_of_true, stdPositiveDivide_eq_pure, stdZero_eq_pure,
      pure_bind] <;>
    fcv_steps

theorem Uniform.fcvPd2Ps [Bindings] (a : Bits 128) (c : Instruction_Context) (md : Bits 2) :
    Uniform (CVTPg2Pf 64 128 32 128 a c md) := by
  unfold CVTPg2Pf
  simp (disch := decide) only [assert_of_true, stdPositiveDivide_eq_pure, stdZero_eq_pure,
    pure_bind]
  fcv_steps

theorem Uniform.fcvSs2Sd [Bindings] (a : Bits 128) (b : Bits 32) :
    Uniform (CVTSf2Sg 32 128 64 32 a b) := by
  unfold CVTSf2Sg
  simp (disch := decide) only [assert_of_true, stdZero_eq_pure, pure_bind]
  fcv_steps

theorem Uniform.fcvSd2Ss [Bindings] (a : Bits 128) (b : Bits 64) (c : Instruction_Context)
    (md : Bits 2) : Uniform (CVTSg2Sf 64 128 32 64 a b c md) := by
  unfold CVTSg2Sf
  simp (disch := decide) only [assert_of_true, stdZero_eq_pure, pure_bind]
  fcv_steps

theorem Uniform.fcvDq2Ps [Bindings] (a : Bits 128) (c : Instruction_Context) (md : Bits 2) :
    Uniform (CVTi2Pf 32 128 32 128 a c md) := by
  unfold CVTi2Pf
  simp (disch := decide) only [assert_of_true, stdPositiveDivide_eq_pure, stdZero_eq_pure,
    pure_bind]
  fcv_steps

theorem Uniform.fcvDq2Pd [Bindings] (n : Int) (h : n = 64 ∨ n = 128) (a : Bits n)
    (c : Instruction_Context) (md : Bits 2) : Uniform (CVTi2Pg 32 n 64 128 a c md) := by
  rcases h with rfl | rfl <;>
    unfold CVTi2Pg <;>
    simp (disch := decide) only [assert_of_true, stdPositiveDivide_eq_pure, stdZero_eq_pure,
      pure_bind] <;>
    fcv_steps

theorem Uniform.fcvPs2Dq [Bindings] (a : Bits 128) (c : Instruction_Context) (md : Bits 2) :
    Uniform (CVTPf2i 32 128 32 128 a c md) := by
  unfold CVTPf2i
  simp (disch := decide) only [assert_of_true, stdPositiveDivide_eq_pure, stdZero_eq_pure,
    pure_bind]
  fcv_steps

theorem Uniform.fcvTps2Dq [Bindings] (a : Bits 128) : Uniform (CVTTPf2i 32 128 32 128 a) := by
  unfold CVTTPf2i
  simp (disch := decide) only [assert_of_true, stdPositiveDivide_eq_pure, stdZero_eq_pure,
    pure_bind]
  fcv_steps

theorem Uniform.fcvPd2Dq [Bindings] (a : Bits 128) (c : Instruction_Context) (md : Bits 2) :
    Uniform (CVTPg2i 64 128 32 128 a c md) := by
  unfold CVTPg2i
  simp (disch := decide) only [assert_of_true, stdPositiveDivide_eq_pure, stdZero_eq_pure,
    pure_bind]
  fcv_steps

theorem Uniform.fcvTpd2Dq [Bindings] (a : Bits 128) : Uniform (CVTTPg2i 64 128 32 128 a) := by
  unfold CVTTPg2i
  simp (disch := decide) only [assert_of_true, stdPositiveDivide_eq_pure, stdZero_eq_pure,
    pure_bind]
  fcv_steps

end Kernel.Proofs.Direct.UserInstr.Fx
