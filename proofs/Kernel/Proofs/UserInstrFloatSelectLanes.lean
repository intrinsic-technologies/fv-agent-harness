import Kernel.Proofs.UserInstrFloatCompareLanes

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec X86.Runtime
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false

open X86.Instructions.Operations

theorem Uniform.fsMinMax (N : Int) (hN : N = 32 ∨ N = 64) (isMax : Bool) (x y : Bits N)
    (daz : Bool) : Uniform (FP.Min_Max (N := N) isMax x y daz) := by
  intro s _
  have ok : LaneOk (mxRun (FP.Min_Max (N := N) isMax x y daz) s.MXCSR) := by
    rcases hN with rfl | rfl
    · exact (FloatTotal.minmax .single x y isMax daz _).lane
    · exact (FloatTotal.minmax .double x y isMax daz _).lane
  obtain ⟨v, hv⟩ := ok
  refine ⟨_,_,.done v (.refl s),?_⟩
  intro z
  rw [(fpMinMax_runs N hN isMax x y daz).run_eq]
  exact congrArg (fun r => (r, overlay s z)) hv

theorem Uniform.fsCompare5 (N : Int) (hN : N = 32 ∨ N = 64) (x y : Bits N) (pred : BitVec 5)
    (daz : Bool) : Uniform (FP.Compare5 (N := N) x y pred daz) := by
  intro s _
  have ok : LaneOk (mxRun (FP.Compare5 (N := N) x y pred daz) s.MXCSR) := by
    rcases hN with rfl | rfl
    · exact (FloatTotal.compare5 .single x y pred daz _).lane
    · exact (FloatTotal.compare5 .double x y pred daz _).lane
  obtain ⟨v, hv⟩ := ok
  refine ⟨_,_,.done v (.refl s),?_⟩
  intro z
  rw [(fpCompare5_runs N hN x y pred daz).run_eq]
  exact congrArg (fun r => (r, overlay s z)) hv

local macro "fs_steps" : tactic => `(tactic| (
  repeat' first
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.fcDaz _ (by decide)
  | with_reducible exact Kernel.Proofs.Direct.UserInstr.FxMove.masks
  | with_reducible exact Uniform.fsMinMax _ (by decide) _ _ _ _
  | with_reducible exact Uniform.fsCompare5 _ (by decide) _ _ _ _
  | with_reducible exact Kernel.Proofs.Direct.UserInstr.FxMove.prioritize _ _
  | with_reducible exact Uniform.check _ _
  | (rw [stdAllOnes_eq_pure] <;> first | exact Uniform.pure _ | decide)
  | (rw [stdZero_eq_pure] <;> first | exact Uniform.pure _ | decide)
  | (with_reducible refine Uniform.fcLanes _ _ _ ?_
     intro i h₀ h₁ acc
     simp (disch := first | decide | (apply decide_eq_true; omega) | omega) only
       [assert_of_true, requireSliceElement_bitVec_eq_pure,
         requireAssignSliceElement_bitVec_eq_pure, pure_bind])
  ))

theorem Uniform.fsMinP [Bindings] (e : Int) (he : e = 32 ∨ e = 64) (a b : Bits 128) :
    Uniform (MINPf e 128 a b) := by
  rcases he with rfl | rfl <;>
    unfold MINPf <;>
    simp (disch := decide) only [assert_of_true, stdPositiveDivide_eq_pure, stdZero_eq_pure,
      pure_bind] <;>
    fs_steps

theorem Uniform.fsMaxP [Bindings] (e : Int) (he : e = 32 ∨ e = 64) (a b : Bits 128) :
    Uniform (MAXPf e 128 a b) := by
  rcases he with rfl | rfl <;>
    unfold MAXPf <;>
    simp (disch := decide) only [assert_of_true, stdPositiveDivide_eq_pure, stdZero_eq_pure,
      pure_bind] <;>
    fs_steps

theorem Uniform.fsMinS [Bindings] (e : Int) (he : e = 32 ∨ e = 64) (a : Bits 128) (b : Bits e) :
    Uniform (MINSf e 128 a b) := by
  rcases he with rfl | rfl <;>
    unfold MINSf <;>
    simp (disch := decide) only [assert_of_true, stdZero_eq_pure, pure_bind] <;>
    fs_steps

theorem Uniform.fsMaxS [Bindings] (e : Int) (he : e = 32 ∨ e = 64) (a : Bits 128) (b : Bits e) :
    Uniform (MAXSf e 128 a b) := by
  rcases he with rfl | rfl <;>
    unfold MAXSf <;>
    simp (disch := decide) only [assert_of_true, stdZero_eq_pure, pure_bind] <;>
    fs_steps

theorem Uniform.fsCmpP [Bindings] (e : Int) (he : e = 32 ∨ e = 64) (a b : Bits 128)
    (imm : Bits 8) : Uniform (CMP3Pf e 128 a b imm) := by
  rcases he with rfl | rfl <;>
    unfold CMP3Pf <;>
    simp (disch := decide) only [assert_of_true, stdPositiveDivide_eq_pure, stdZero_eq_pure,
      stdAllOnes_eq_pure, pure_bind] <;>
    fs_steps

theorem Uniform.fsCmpS [Bindings] (e : Int) (he : e = 32 ∨ e = 64) (a : Bits 128) (b : Bits e)
    (imm : Bits 8) : Uniform (CMP3Sf e 128 e a b imm) := by
  rcases he with rfl | rfl <;>
    unfold CMP3Sf <;>
    simp (disch := first | decide | omega) only [assert_of_true, stdZero_eq_pure,
      stdAllOnes_eq_pure, requireSliceLow_bitVec_eq_pure, pure_bind] <;>
    fs_steps

end Kernel.Proofs.Direct.UserInstr.Fx
