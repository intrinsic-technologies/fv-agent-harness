import Kernel.Proofs.FxStateUserInstrDiff
import X86.Helpers.FP87.Compare

namespace Kernel.Proofs.Direct.UserInstr.Fx.Arith
open X86 X86.Helpers X86.Runtime X86Proofs X86Proofs.FloatTotal
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 8192

theorem compare (x y : F80_Type) (ordered d : Bool) (ok : d = true → finite (fp87Class y)) :
    ∃ v, FP87.Compare x y ordered d = .ok v := by
  have diff (hx : finite (fp87Class x)) (hc : finite (fp87Class y)) :
      ∃ v, Emulate_FSUB_For_Compare x y = .ok v := difference x y hx hc
  unfold FP87.Compare
  simp (disch := decide) only [stdZero_eq_pure,pure_bind,classify_eq x,classify_eq y,ok_bind]
  generalize he : Emulate_FSUB_For_Compare x y = action at diff ⊢
  generalize hx : fp87Class x = cx at diff ⊢
  generalize hy : fp87Class y = cy at diff ok ⊢
  cases d <;> simp only [Bool.false_eq_true,↓reduceIte] <;> split
  all_goals try (rename_i pair; cases pair)
  all_goals
    try
      obtain ⟨v,rfl⟩ := diff rfl (by first | rfl | exact ok rfl)
      simp only [ok_bind,read_ofValue _ (by decide : (0 : Int) ≤ 80),pure_bind,
        classify_eq,F80_Type.Sign.partial,readSlice_ofValue]
  all_goals repeat' first | exact ⟨_,rfl⟩ | split

end Kernel.Proofs.Direct.UserInstr.Fx.Arith
