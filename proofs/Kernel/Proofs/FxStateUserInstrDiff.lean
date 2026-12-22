import Kernel.Proofs.FxStateUserInstrExact
import X86Proofs.Core.X87
import X86.Helpers.Emulate_FSUB_For_Compare

namespace Kernel.Proofs.Direct.UserInstr.Fx.Arith
open X86 X86.Helpers X86.Runtime X86Proofs X86Proofs.FloatTotal
open scoped X86.Runtime.Syntax
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option pp.structureInstances false

private theorem len64 (x : Bits 64) :
    (liftM (remember (Std.Bits.Length (size := 64) x)) : FloatTotal.Result _) =
      .ok ⟨64,rfl⟩ := rfl

private theorem len15 (x : Bits 15) :
    (liftM (remember (Std.Bits.Length (size := 15) x)) : FloatTotal.Result _) =
      .ok ⟨15,rfl⟩ := rfl

private theorem one :
    FP87.One 0 = .ok 0x3fff8000000000000000#80 := rfl

private theorem bias :
    Unsigned (F80_Type.Exponent 0x3fff8000000000000000#80) = 16383 := rfl

private theorem ones :
    (Std.Bits.All_Ones 15 : FloatTotal.Result (Bits 15)) = .ok 0x7fff#15 := rfl

private theorem count :
    ∃ f : (w : Int) → Bits w → Int, ∀ (w : Int) (x : Bits w), 0 ≤ w →
      Std.Bits.Count_Leading_Zero_Bits (size := w) x = .ok (f w x) :=
  ⟨fun _ x => leadingZeros x,fun _ x h => leading_ok h x⟩

theorem compareResult (n e : Int) (lo : -16445 ≤ e) :
    ∃ v, Emulate_FP87_CompareResult n e = .ok v := by
  have shift : 0 ≤ e + 16383 + 64 - 2 := by omega
  obtain ⟨f,lead⟩ := count
  unfold Emulate_FP87_CompareResult
  split
  · exact ⟨_,rfl⟩
  simp only [one,ok_bind,len64,len15,ones,bias,show Unsigned 0x7fff#15 = 32767 from rfl]
  simp (disch := decide) only [requireSliceLow_int_eq_pure,lead,
    stdExp_two_eq_ok _ shift,stdExp_two_eq_ok 64 (by decide),rational_eq _ 1 _ _ _ (by decide),
    stdTruncatedDivide_eq_pure _ 2 (by decide),pure_bind,ok_bind]
  repeat' first | exact ⟨_,rfl⟩ | split

def finite (c : FP87_Class_Type) : Bool :=
  (c == .FP87_Class_Normal) || (c == .FP87_Class_Denormal) || (c == .FP87_Class_Zero)

theorem difference (x y : BitVec 80) (hx : finite (fp87Class x)) (hy : finite (fp87Class y)) :
    ∃ v, Emulate_FSUB_For_Compare x y = .ok v := by
  obtain ⟨⟨n,e⟩,sum,lo⟩ := exactSum x y true
  obtain ⟨v,hv⟩ := compareResult n e lo
  unfold finite at hx hy
  unfold Emulate_FSUB_For_Compare
  simp only [classify_eq,ok_bind,pure_bind,hx,hy,assert_of_true,sum]
  exact ⟨v,hv⟩

end Kernel.Proofs.Direct.UserInstr.Fx.Arith
