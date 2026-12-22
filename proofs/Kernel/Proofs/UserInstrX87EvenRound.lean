import Kernel.Proofs.UserInstrX87EvenArith

namespace Kernel.Proofs.Direct.UserInstr.Fx.X87Even
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem result (mag den e l : Int) (sg : Runtime.Bit) (p : Int) (rc : Runtime.Bits 2)
    (hd : 0 < den) (hp : p = 24 ∨ p = 53 ∨ p = 64) :
    Uniform (Emulate_FP87_Result mag den e l sg p rc : Action _) := by
  rcases hp with rfl | rfl | rfl <;>
  · unfold Emulate_FP87_Result
    x87_run

macro_rules | `(tactic| x87_leaf_rule X86.Helpers.Emulate_FP87_Result) => `(tactic|
  exact Kernel.Proofs.Direct.UserInstr.Fx.X87Even.result _ _ _ _ _ _ _ (by x87_arith) (by decide))
macro_rules | `(tactic| x87_bind_rule X86.Helpers.Emulate_FP87_Result) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    (Kernel.Proofs.Direct.UserInstr.Fx.X87Even.result _ _ _ _ _ _ _ (by x87_arith) (by decide))
    (fun _ => ?_))

theorem getRounding : Uniform (FP87.Get_Rounding_Mode : Action Rounding_Mode) := by
  unfold FP87.Get_Rounding_Mode
  refine Uniform.bind (readLeaf (fun _ => rfl) (fun _ _ => rfl)) (fun rc => ?_)
  have lt : rc.toNat < 4 := rc.isLt
  have h : Runtime.Unsigned rc = 0 ∨ Runtime.Unsigned rc = 1 ∨ Runtime.Unsigned rc = 2 ∨
      Runtime.Unsigned rc = 3 := by
    simp only [unsigned_eq]
    omega
  rcases h with h | h | h | h <;> simp only [h] <;> x87_run

macro_rules | `(tactic| x87_leaf_rule X86.Helpers.FP87.Get_Rounding_Mode) => `(tactic|
  exact Kernel.Proofs.Direct.UserInstr.Fx.X87Even.getRounding)
macro_rules | `(tactic| x87_bind_rule X86.Helpers.FP87.Get_Rounding_Mode) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    Kernel.Proofs.Direct.UserInstr.Fx.X87Even.getRounding (fun _ => ?_))

theorem sliceBind {β : Type} {x lo w : Int} {k : Runtime.Bits w → Action β}
    (hlo : 0 ≤ lo) (hw : 0 ≤ w) (hk : ∀ b, Uniform (k b)) :
    Uniform (Runtime.requireSliceLow x lo w >>= k) := by
  rw [X86Proofs.requireSliceLow_int_eq_pure x hlo hw]
  exact pureBind (hk _)

macro_rules | `(tactic| x87_bind_rule X86.Runtime.requireSliceLow) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.X87Even.sliceBind (by decide) (by decide) (fun _ => ?_))

set_option maxRecDepth 60000 in
theorem emulateAdd (x y : F80_Type) (sub : Bool)
    (hx : fp87Class x = .FP87_Class_Normal ∨ fp87Class x = .FP87_Class_Denormal ∨
      fp87Class x = .FP87_Class_Zero)
    (hy : fp87Class y = .FP87_Class_Normal ∨ fp87Class y = .FP87_Class_Denormal ∨
      fp87Class y = .FP87_Class_Zero)
    (hne : fp87Class x ≠ .FP87_Class_Zero ∨ fp87Class y ≠ .FP87_Class_Zero) :
    Uniform (Emulate_FP87_Add x y sub : Action _) := by
  unfold Emulate_FP87_Add
  simp only [classify_eq]
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    first
    | (exfalso; simp [hx, hy] at hne; done)
    | (simp only [hx, hy]; x87_run)

theorem emulateMul (x y : F80_Type)
    (hx : fp87Class x = .FP87_Class_Normal ∨ fp87Class x = .FP87_Class_Denormal)
    (hy : fp87Class y = .FP87_Class_Normal ∨ fp87Class y = .FP87_Class_Denormal) :
    Uniform (Emulate_FMUL x y : Action _) := by
  unfold Emulate_FMUL
  simp only [classify_eq]
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp only [hx, hy] <;> x87_run

theorem emulateDiv (x y : F80_Type)
    (hx : fp87Class x = .FP87_Class_Normal ∨ fp87Class x = .FP87_Class_Denormal)
    (hy : fp87Class y = .FP87_Class_Normal ∨ fp87Class y = .FP87_Class_Denormal) :
    Uniform (Emulate_FDIV x y : Action _) := by
  have hd := nonzero y hy
  unfold Emulate_FDIV
  simp only [classify_eq]
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp only [hx, hy] <;> x87_run

macro_rules | `(tactic| x87_bind_rule X86.Helpers.Emulate_FP87_Add) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    (Kernel.Proofs.Direct.UserInstr.Fx.X87Even.emulateAdd _ _ _ (by x87_cls) (by x87_cls) (by x87_cls))
    (fun _ => ?_))
macro_rules | `(tactic| x87_bind_rule X86.Helpers.Emulate_FMUL) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    (Kernel.Proofs.Direct.UserInstr.Fx.X87Even.emulateMul _ _ (by x87_cls) (by x87_cls))
    (fun _ => ?_))
macro_rules | `(tactic| x87_bind_rule X86.Helpers.Emulate_FDIV) => `(tactic|
  refine Kernel.Proofs.Direct.UserInstr.Fx.Uniform.bind
    (Kernel.Proofs.Direct.UserInstr.Fx.X87Even.emulateDiv _ _ (by x87_cls) (by x87_cls))
    (fun _ => ?_))

macro_rules | `(tactic| x87_leaf_rule X86.Helpers.Emulate_FP87_Add) => `(tactic|
  exact Kernel.Proofs.Direct.UserInstr.Fx.X87Even.emulateAdd _ _ _ (by x87_cls) (by x87_cls) (by x87_cls))
macro_rules | `(tactic| x87_leaf_rule X86.Helpers.Emulate_FMUL) => `(tactic|
  exact Kernel.Proofs.Direct.UserInstr.Fx.X87Even.emulateMul _ _ (by x87_cls) (by x87_cls))
macro_rules | `(tactic| x87_leaf_rule X86.Helpers.Emulate_FDIV) => `(tactic|
  exact Kernel.Proofs.Direct.UserInstr.Fx.X87Even.emulateDiv _ _ (by x87_cls) (by x87_cls))

def Flagged (y : F80_Type) (d : Bool) : Prop :=
  d = true → fp87Class y = .FP87_Class_Normal ∨ fp87Class y = .FP87_Class_Denormal

theorem flagged_false (y : F80_Type) : Flagged y false := fun h => absurd h (by decide)

theorem add (x y : F80_Type) (d : Bool) (hd : Flagged y d) :
    Uniform (FP87.Add x y d : Action _) := by
  unfold FP87.Add
  simp only [classify_eq]
  cases d with
  | false => cases hx : fp87Class x <;> cases hy : fp87Class y <;> x87_run
  | true => rcases hd rfl with hy | hy <;> cases hx : fp87Class x <;> x87_run

theorem multiply (x y : F80_Type) (d : Bool) (hd : Flagged y d) :
    Uniform (FP87.Multiply x y d : Action _) := by
  unfold FP87.Multiply
  simp only [classify_eq]
  cases d with
  | false => cases hx : fp87Class x <;> cases hy : fp87Class y <;> x87_run
  | true => rcases hd rfl with hy | hy <;> cases hx : fp87Class x <;> x87_run

theorem subtract (x y : F80_Type) (dx dy : Bool) (hdx : Flagged x dx) (hdy : Flagged y dy) :
    Uniform (FP87.Subtract x y dx dy : Action _) := by
  unfold FP87.Subtract
  simp only [classify_eq]
  cases dx <;> cases dy
  · cases hx : fp87Class x <;> cases hy : fp87Class y <;> x87_run
  · rcases hdy rfl with hy | hy <;> cases hx : fp87Class x <;> x87_run
  · rcases hdx rfl with hx | hx <;> cases hy : fp87Class y <;> x87_run
  · rcases hdx rfl with hx | hx <;> rcases hdy rfl with hy | hy <;> x87_run

theorem divide (x y : F80_Type) (dx dy : Bool) (hdx : Flagged x dx) (hdy : Flagged y dy) :
    Uniform (FP87.Divide x y dx dy : Action _) := by
  unfold FP87.Divide
  simp only [classify_eq]
  cases dx <;> cases dy
  · cases hx : fp87Class x <;> cases hy : fp87Class y <;> x87_run
  · rcases hdy rfl with hy | hy <;> cases hx : fp87Class x <;> x87_run
  · rcases hdx rfl with hx | hx <;> cases hy : fp87Class y <;> x87_run
  · rcases hdx rfl with hx | hx <;> rcases hdy rfl with hy | hy <;> x87_run

end Kernel.Proofs.Direct.UserInstr.Fx.X87Even
