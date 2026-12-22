import Kernel.Proofs.PrepCopySimdLane

namespace Kernel.Proofs.Direct.UserInstr.FxMove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

private theorem twoLanes {α : Type} {init : α} {body : Int → α → Fx.Action (ForInStep α)}
    (step : ∀ i, i = 0 ∨ i = 1 → ∀ v, Fx.Uniform (body i v)) :
    Fx.Uniform (forIn ([0,1] : List Int) init body) := by
  rw [List.forIn_cons]
  refine (step 0 (.inl rfl) init).bind (fun res => ?_)
  cases res with
  | done v => exact Fx.Uniform.pure v
  | yield v =>
    show Fx.Uniform (forIn ([1] : List Int) v body)
    rw [List.forIn_cons]
    refine (step 1 (.inr rfl) v).bind (fun res => ?_)
    cases res with
    | done y => exact Fx.Uniform.pure y
    | yield y => exact Fx.Uniform.pure y

theorem piSingle (old : BitVec 128) (src : BitVec 64) :
    Fx.Uniform (Instructions.Operations.CVTPI2PS old src) := by
  unfold Instructions.Operations.CVTPI2PS
  simp (config := {decide := true}) only [x86_runtime,pure_bind]
  refine masks.bind (fun mask => ?_)
  refine rounding.bind (fun rc => ?_)
  refine (Fx.Uniform.lift (decodeRoundingMode_eq rc)).bind (fun rm => ?_)
  apply Fx.Uniform.bind
  · apply twoLanes
    rintro i _ ⟨_,_⟩
    refine (signedLane 32 32 (.inl rfl) (.inl rfl) _ rm).bind (fun pair => ?_)
    refine (prioritize pair.2 mask).bind (fun _ => ?_)
    exact Fx.Uniform.pure _
  · rintro ⟨_,_⟩
    exact (Fx.Uniform.check _ _).bind (fun _ => Fx.Uniform.pure _)

theorem piDouble (c : Instruction_Context) (m : BitVec 2) (src : BitVec 64) :
    Fx.Uniform (Instructions.Operations.CVTi2Pf 32 64 64 128 src c m) := by
  unfold Instructions.Operations.CVTi2Pf
  simp (config := {decide := true}) only [x86_runtime,Int.reduceBEq,Bool.true_or,
    Bool.or_true,pure_bind]
  refine masks.bind (fun mask => ?_)
  split
  all_goals
    try refine rounding.bind (fun _ => ?_)
    refine (Fx.Uniform.lift (decodeRoundingMode_eq _)).bind (fun rm => ?_)
    apply Fx.Uniform.bind
    · apply twoLanes
      rintro i hi ⟨_,_⟩
      rcases hi with rfl|rfl <;>
        simp (config := {decide := true}) only [x86_runtime,pure_bind]
      all_goals
        refine (signedLane 32 64 (.inl rfl) (.inr rfl) _ rm).bind (fun _ => ?_)
        exact Fx.Uniform.pure _
    · rintro ⟨_,_⟩
      try split
      all_goals exact (Fx.Uniform.check _ _).bind (fun _ => Fx.Uniform.pure _)

end Kernel.Proofs.Direct.UserInstr.FxMove
