import Kernel.Proofs.PrepCopySimdLane
import Kernel.Proofs.PrepPciSimdToInt
import Kernel.Proofs.FxStateUserInstrComi
import X86Proofs.Core.Float

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec X86.Runtime
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false

open X86.Instructions.Operations

theorem Uniform.fcDaz [Bindings] (size : Int) (h : (size == 16) = false) :
    Uniform (FP.Get_DAZ size) :=
  Uniform.read (getDAZ_run size h) (fun _ _ => rfl)

theorem Uniform.fcToInt (N M : Int) (hn : N = 32 ∨ N = 64) (hm : M = 32 ∨ M = 64)
    (x : Bits N) (daz : Bool) (rm : Rounding_Mode) :
    Uniform (liftM (FP.To_Int (N := N) x true M daz rm false)) := by
  obtain ⟨_, h⟩ := toInt_total N M hn hm x daz rm
  exact Uniform.lift h

theorem Uniform.fcCompare (N : Int) (hN : N = 32 ∨ N = 64) (x y : Bits N) (sig daz : Bool) :
    Uniform (FP.Compare (N := N) x y sig daz) := by
  intro s _
  have ok : LaneOk (mxRun (FP.Compare (N := N) x y sig daz) s.MXCSR) := by
    rcases hN with rfl | rfl
    · exact (FloatTotal.compare_lane .single x y sig daz _).lane
    · exact (FloatTotal.compare_lane .double x y sig daz _).lane
  obtain ⟨v, hv⟩ := ok
  refine ⟨_,_,.done v (.refl s),?_⟩
  intro z
  rw [(fpCompare_runs N hN x y sig daz).run_eq]
  exact congrArg (fun r => (r, overlay s z)) hv

theorem Uniform.fcEachLane {β : Type} (xs : List Int) (init : β)
    (body : Int → β → Action (ForInStep β))
    (ok : ∀ i ∈ xs, ∀ acc, Uniform (body i acc)) :
    Uniform (forIn xs init body) := by
  induction xs generalizing init with
  | nil => exact Uniform.pure _
  | cons i xs ih =>
    rw [List.forIn_cons]
    refine Uniform.bind (ok i List.mem_cons_self init) ?_
    intro step
    cases step with
    | done r => exact Uniform.pure _
    | yield r => exact ih r (fun j hj => ok j (List.mem_cons_of_mem i hj))

theorem Uniform.fcLanes {β : Type} (last : Int) (init : β)
    (body : Int → β → Action (ForInStep β))
    (ok : ∀ i, 0 ≤ i → i ≤ last → ∀ acc, Uniform (body i acc)) :
    Uniform (forIn (intRange 0 last) init body) := by
  apply Uniform.fcEachLane
  intro i hi
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
  have := List.mem_range.mp ha
  exact ok _ (by omega) (by omega)

local macro "fc_steps" : tactic => `(tactic| (
  repeat' first
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.fcDaz _ (by decide)
  | with_reducible exact Kernel.Proofs.Direct.UserInstr.FxMove.masks
  | with_reducible exact Kernel.Proofs.Direct.UserInstr.FxMove.rounding
  | with_reducible exact Uniform.lift (decodeRoundingMode_eq _)
  | with_reducible exact Uniform.fcToInt _ _ (by decide) (by decide) _ _ _
  | with_reducible exact Uniform.fcCompare _ (by decide) _ _ _ _
  | with_reducible exact Kernel.Proofs.Direct.UserInstr.FxMove.prioritize _ _
  | with_reducible exact Uniform.check _ _
  | with_reducible exact Uniform.flag _ _ (by decide)
  | (with_reducible refine Uniform.fcLanes _ _ _ ?_
     intro i h₀ h₁ acc
     simp (disch := first | decide | (apply decide_eq_true; omega) | omega) only
       [assert_of_true, requireSliceElement_bitVec_eq_pure,
         requireAssignSliceElement_bitVec_eq_pure, pure_bind])
  ))

theorem Uniform.fcCvttPs [Bindings] (n : Int) (h : n = 64 ∨ n = 128) (a : Bits n) :
    Uniform (CVTTPf2i 32 n 32 64 a) := by
  rcases h with rfl | rfl <;>
    unfold CVTTPf2i <;>
    simp (disch := decide) only [assert_of_true, stdPositiveDivide_eq_pure, stdZero_eq_pure,
      pure_bind] <;>
    fc_steps

theorem Uniform.fcCvtPs [Bindings] (n : Int) (h : n = 64 ∨ n = 128) (a : Bits n)
    (c : Instruction_Context) (md : Bits 2) : Uniform (CVTPf2i 32 n 32 64 a c md) := by
  rcases h with rfl | rfl <;>
    unfold CVTPf2i <;>
    simp (disch := decide) only [assert_of_true, stdPositiveDivide_eq_pure, stdZero_eq_pure,
      pure_bind] <;>
    fc_steps

theorem Uniform.fcCvttPd [Bindings] (a : Bits 128) : Uniform (CVTTPg2i 64 128 32 64 a) := by
  unfold CVTTPg2i
  simp (disch := decide) only [assert_of_true, stdPositiveDivide_eq_pure, stdZero_eq_pure,
    pure_bind]
  fc_steps

theorem Uniform.fcCvtPd [Bindings] (a : Bits 128) (c : Instruction_Context) (md : Bits 2) :
    Uniform (CVTPg2i 64 128 32 64 a c md) := by
  unfold CVTPg2i
  simp (disch := decide) only [assert_of_true, stdPositiveDivide_eq_pure, stdZero_eq_pure,
    pure_bind]
  fc_steps

theorem Uniform.fcCvttSi [Bindings] (e r w : Int) (he : e = 32 ∨ e = 64) (hr : r = e ∨ r = 128)
    (hw : w = 32 ∨ w = 64) (a : Bits r) : Uniform (CVTTSf2SI e r w a) := by
  rcases he with rfl | rfl <;> rcases hr with rfl | rfl <;> rcases hw with rfl | rfl <;>
    unfold CVTTSf2SI <;>
    simp (disch := first | decide | omega) only [assert_of_true, stdZero_eq_pure,
      requireSliceLow_bitVec_eq_pure, pure_bind] <;>
    fc_steps

theorem Uniform.fcCvtSi [Bindings] (e r w : Int) (he : e = 32 ∨ e = 64) (hr : r = e ∨ r = 128)
    (hw : w = 32 ∨ w = 64) (a : Bits r) (c : Instruction_Context) (md : Bits 2) :
    Uniform (CVTSf2SI e r w a c md) := by
  rcases he with rfl | rfl <;> rcases hr with rfl | rfl <;> rcases hw with rfl | rfl <;>
    unfold CVTSf2SI <;>
    simp (disch := first | decide | omega) only [assert_of_true, stdZero_eq_pure,
      requireSliceLow_bitVec_eq_pure, pure_bind] <;>
    fc_steps

theorem Uniform.fcComis [Bindings] (e : Int) (he : e = 32 ∨ e = 64) (a : Bits 128) (b : Bits e)
    (c : Instruction_Context) (md : Bits 2) : Uniform (COMISf e 128 a b c md) := by
  rcases he with rfl | rfl <;>
    unfold COMISf RFLAGS.setSF RFLAGS.setZF RFLAGS.setPF RFLAGS.setOF RFLAGS.setAF
      RFLAGS.setCF <;>
    simp (disch := decide) only [assert_of_true, stdZero_eq_pure, pure_bind] <;>
    fc_steps

theorem Uniform.fcUcomis [Bindings] (e : Int) (he : e = 32 ∨ e = 64) (a : Bits 128) (b : Bits e)
    (c : Instruction_Context) (md : Bits 2) : Uniform (UCOMISf e 128 a b c md) := by
  rcases he with rfl | rfl <;>
    unfold UCOMISf RFLAGS.setSF RFLAGS.setZF RFLAGS.setPF RFLAGS.setOF RFLAGS.setAF
      RFLAGS.setCF <;>
    simp (disch := decide) only [assert_of_true, stdZero_eq_pure, pure_bind] <;>
    fc_steps

end Kernel.Proofs.Direct.UserInstr.Fx
