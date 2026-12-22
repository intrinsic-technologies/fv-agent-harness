import Kernel.Proofs.FxStateUserInstrStack
import X86Proofs.Core.Float

namespace Kernel.Proofs.Direct.UserInstr.FxMove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

theorem masks : Fx.Uniform MXCSR.Exception_Masks :=
  Fx.Uniform.read mxcsrMasks_run (fun _ _ => rfl)

theorem rounding : Fx.Uniform MXCSR.RC :=
  Fx.Uniform.read mxcsrRC_run (fun _ _ => rfl)

theorem signedLane (e w : Int) (he : e = 32 ∨ e = 64) (hw : w = 32 ∨ w = 64)
    (x : Runtime.Bits e) (rm : Rounding_Mode) :
    Fx.Uniform (FP.From_Int (source_size := e) x true w rm) := by
  intro s _
  have ok : LaneOk (mxRun (FP.From_Int (source_size := e) x true w rm) s.MXCSR) := by
    rcases hw with rfl|rfl
    · exact (FloatTotal.from_int .single (.inr he) x rm _).lane
    · exact (FloatTotal.from_int .double (.inr he) x rm _).lane
  obtain ⟨v,hv⟩ := ok
  refine ⟨_,_,.done v (.refl s),?_⟩
  intro z
  rw [(fpFromInt_runs e w he hw x rm).run_eq]
  exact congrArg (fun r => (r,Fx.overlay s z)) hv

theorem prioritize (f mask : BitVec 6) :
    Fx.Uniform (liftM (FP.Prioritize_Operand_Exceptions f mask)) := by
  have h : ∃ v, FP.Prioritize_Operand_Exceptions f mask = .ok v := by
    unfold FP.Prioritize_Operand_Exceptions
    dsimp only
    repeat' first | split | exact ⟨_,rfl⟩
  obtain ⟨_,hv⟩ := h
  exact Fx.Uniform.lift hv

theorem scalar (e w : Int) (he : e = 32 ∨ e = 64) (hw : w = 32 ∨ w = 64)
    (c : Instruction_Context) (m : BitVec 2) (v : BitVec 128) (x : Runtime.Bits e) :
    Fx.Uniform (Instructions.Operations.CVTSI2Sf e 128 w e v x c m) := by
  rcases he with rfl|rfl <;> rcases hw with rfl|rfl <;>
    unfold Instructions.Operations.CVTSI2Sf <;>
    simp (config := {decide := true}) only [x86_runtime,Int.reduceBEq,Bool.true_or,
      Bool.or_true,pure_bind]
  all_goals
    refine masks.bind (fun _ => ?_)
    split
  all_goals
    try refine rounding.bind (fun _ => ?_)
    refine (Fx.Uniform.lift (decodeRoundingMode_eq _)).bind (fun rm => ?_)
    apply Fx.Uniform.bind
    · exact signedLane _ _ (by decide) (by decide) _ rm
    intro result
    try split
    all_goals exact (Fx.Uniform.check _ _).bind (fun _ => Fx.Uniform.pure _)

end Kernel.Proofs.Direct.UserInstr.FxMove
