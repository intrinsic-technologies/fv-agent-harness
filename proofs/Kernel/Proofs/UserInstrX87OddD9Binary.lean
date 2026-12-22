import Kernel.Proofs.UserInstrX87OddD9Unary
import Kernel.Proofs.UserInstrX87OddSlice
import Kernel.Proofs.UserInstrX87EvenArith

namespace Kernel.Proofs.Direct.UserInstr.X87Odd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Fx
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

theorem quiet_snan (x : F80_Type) (h : fp87Class x = .FP87_Class_SNaN) :
    FP87.Quietize_NaN x = .ok (F80_Type.setMantissa x
      (F80_Type.Mantissa x ||| (0x4000000000000000 : Runtime.Bits 64))) :=
  Fx.X87Even.quietNaN_eq x (.inr h)

theorem quiet_qnan (x : F80_Type) (h : fp87Class x = .FP87_Class_QNaN) :
    FP87.Quietize_NaN x = .ok (F80_Type.setMantissa x
      (F80_Type.Mantissa x ||| (0x4000000000000000 : Runtime.Bits 64))) :=
  Fx.X87Even.quietNaN_eq x (.inl h)

theorem nan_qq (x y : F80_Type) (hx : fp87Class x = .FP87_Class_QNaN)
    (hy : fp87Class y = .FP87_Class_QNaN) :
    FP87.Get_NAN_Result x y = .ok (Fx.X87Even.nanResult x y) :=
  Fx.X87Even.nanResult_eq x y (.inl hx) (.inl hy)

theorem nan_qs (x y : F80_Type) (hx : fp87Class x = .FP87_Class_QNaN)
    (hy : fp87Class y = .FP87_Class_SNaN) :
    FP87.Get_NAN_Result x y = .ok (Fx.X87Even.nanResult x y) :=
  Fx.X87Even.nanResult_eq x y (.inl hx) (.inr hy)

theorem nan_sq (x y : F80_Type) (hx : fp87Class x = .FP87_Class_SNaN)
    (hy : fp87Class y = .FP87_Class_QNaN) :
    FP87.Get_NAN_Result x y = .ok (Fx.X87Even.nanResult x y) :=
  Fx.X87Even.nanResult_eq x y (.inr hx) (.inl hy)

theorem nan_ss (x y : F80_Type) (hx : fp87Class x = .FP87_Class_SNaN)
    (hy : fp87Class y = .FP87_Class_SNaN) :
    FP87.Get_NAN_Result x y = .ok (Fx.X87Even.nanResult x y) :=
  Fx.X87Even.nanResult_eq x y (.inr hx) (.inr hy)

theorem quiet_nan_ss (x y : F80_Type) (hx : fp87Class x = .FP87_Class_SNaN)
    (hy : fp87Class y = .FP87_Class_SNaN) :
    FP87.Quietize_NaN (Fx.X87Even.nanResult x y) = .ok (F80_Type.setMantissa
      (Fx.X87Even.nanResult x y)
      (F80_Type.Mantissa (Fx.X87Even.nanResult x y) ||| (0x4000000000000000 : Runtime.Bits 64))) :=
  Fx.X87Even.quietNaN_eq _ (.inr (Fx.X87Even.nanResult_class x y _ hx hy))

variable [inst : Bindings]

def Atan2Total (inst : Bindings) : Prop :=
  ∀ (x y : F80_Type), ∃ v, ∀ s : BusCpu,
    ExceptT.run ((Emulate_FPATAN.Binding.call (σ := Uart.Bus) x y).run s) = some (.ok v)

theorem atan2Total {i : Fin 16} {s : BusCpu} (d : DecoderState inst i s) : Atan2Total inst := by
  obtain ⟨e,a,env,rfl⟩ := d.platform
  exact env.2.2.1.2.2.2.2.2.2.2.1

theorem PUniform.atan2 (hb : Atan2Total inst) (x y : F80_Type) :
    PUniform (Emulate_FPATAN x y : PAction _) := by
  obtain ⟨v,hv⟩ := hb x y
  unfold Emulate_FPATAN
  exact PUniform.callOf hv

def MulLog2Total (inst : Bindings) : Prop :=
  ∀ (x y : F80_Type), ∃ v, ∀ s : BusCpu,
    ExceptT.run ((Emulate_FYL2X.Binding.call (σ := Uart.Bus) x y).run s) = some (.ok v)

theorem mulLog2Total {i : Fin 16} {s : BusCpu} (d : DecoderState inst i s) : MulLog2Total inst := by
  obtain ⟨e,a,env,rfl⟩ := d.platform
  exact env.2.2.1.2.2.2.2.2.2.2.2.1

theorem PUniform.mulLog2 (hb : MulLog2Total inst) (x y : F80_Type) :
    PUniform (Emulate_FYL2X x y : PAction _) := by
  obtain ⟨v,hv⟩ := hb x y
  unfold Emulate_FYL2X
  exact PUniform.callOf hv

def MulLog2p1Total (inst : Bindings) : Prop :=
  ∀ (x y : F80_Type), ∃ v, ∀ s : BusCpu,
    ExceptT.run ((Emulate_FYL2XP1.Binding.call (σ := Uart.Bus) x y).run s) = some (.ok v)

theorem mulLog2p1Total {i : Fin 16} {s : BusCpu} (d : DecoderState inst i s) : MulLog2p1Total inst := by
  obtain ⟨e,a,env,rfl⟩ := d.platform
  exact env.2.2.1.2.2.2.2.2.2.2.2.2

theorem PUniform.mulLog2p1 (hb : MulLog2p1Total inst) (x y : F80_Type) :
    PUniform (Emulate_FYL2XP1 x y : PAction _) := by
  obtain ⟨v,hv⟩ := hb x y
  unfold Emulate_FYL2XP1
  exact PUniform.callOf hv

set_option hygiene false in
local macro "p_rest" : tactic => `(tactic| (
  (try unfold FP87_Status.setSF)
  (try unfold FP87_Status.setC0)
  (try unfold FP87_Status.setC1)
  (try unfold FP87_Status.setC2)
  (try unfold FP87_Status.setC3)
  repeat' first
  | with_reducible refine PUniform.total ?_
  | (with_reducible refine PUniform.getThen _ (fun _ _ => ?_) (fun _ => ?_)); rfl
  | with_reducible refine PUniform.bind ?_ (fun _ => ?_)
  | with_reducible refine PUniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact PUniform.pure _
  | exact PUniform.exp2m1 (exp2m1Total d) _
  | exact PUniform.sin (sinTotal d) _
  | exact PUniform.cos (cosTotal d) _
  | exact PUniform.sincos (sincosTotal d) _
  | exact PUniform.tan (tanTotal d) _
  | exact PUniform.atan2 (atan2Total d) _ _
  | exact PUniform.mulLog2 (mulLog2Total d) _ _
  | exact PUniform.mulLog2p1 (mulLog2p1Total d) _ _
  | (refine PUniform.lift (quietOk _ (.inl ?_)); assumption)
  | (refine PUniform.lift (quietOk _ (.inr ?_)); assumption)
  | exact PUniform.readOf _ (by decide)
  | exact PUniform.lift ⟨_,rfl⟩
  | with_reducible exact Uniform.recordAny env _ _
  | exact Uniform.info env _ _ false _ _ (fun h => nomatch h)
  | (with_reducible refine Uniform.getThen _ (fun _ _ => ?_) (fun _ => ?_)); rfl
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.pop
  | with_reducible exact Uniform.push
  | with_reducible exact Uniform.fswBit _ _
  | with_reducible exact Uniform.process _
  | with_reducible exact Uniform.unspecified _ (by decide)
  | with_reducible exact Uniform.writeSTi 0 (by decide) _
  | with_reducible exact Uniform.writeSTi 1 (by decide) _
  | with_reducible exact Uniform.empty 0 (by decide)
  | with_reducible exact Uniform.empty 1 (by decide)
  | with_reducible exact Uniform.empty 7 (by decide)
  | with_reducible exact Uniform.unmasked _
  | with_reducible exact Uniform.zeroOk (by decide)
  | with_reducible exact Uniform.dmRead
  | with_reducible exact Uniform.roundMode
  | with_reducible exact Uniform.pi
  | with_reducible exact Uniform.c2
  | dsimp only
  | split))

variable {i : Fin 16} {s : BusCpu}

theorem PUniform.atanNormal (d : DecoderState inst i s) (x y : F80_Type)
    (hx : fp87Class x = .FP87_Class_Normal) : PUniform (FP87.Atan x y : PAction _) := by
  unfold FP87.Atan
  simp only [classify_eq,pliftM_ok_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,pliftM_ok_bind,setExpPartial_eq,setSignPartial_eq,
      writeExp_ofValue,writeSign_ofValue,expPartial_ofValue,read_ofValue,stdZeroExtend_eq_pure,
      pure_bind]) <;>
    p_rest

theorem PUniform.atanUnsupported (_d : DecoderState inst i s) (x y : F80_Type)
    (hx : fp87Class x = .FP87_Class_Unsupported) : PUniform (FP87.Atan x y : PAction _) := by
  unfold FP87.Atan
  simp only [classify_eq,pliftM_ok_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,pliftM_ok_bind,setExpPartial_eq,setSignPartial_eq,
      writeExp_ofValue,writeSign_ofValue,expPartial_ofValue,read_ofValue,stdZeroExtend_eq_pure,
      pure_bind]) <;>
    p_rest

theorem PUniform.atanQNaN (_d : DecoderState inst i s) (x y : F80_Type)
    (hx : fp87Class x = .FP87_Class_QNaN) : PUniform (FP87.Atan x y : PAction _) := by
  unfold FP87.Atan
  simp only [classify_eq,pliftM_ok_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,pliftM_ok_bind,setExpPartial_eq,setSignPartial_eq,
      writeExp_ofValue,writeSign_ofValue,expPartial_ofValue,read_ofValue,stdZeroExtend_eq_pure,
      pure_bind]) <;>
    p_rest

theorem PUniform.atanSNaN (_d : DecoderState inst i s) (x y : F80_Type)
    (hx : fp87Class x = .FP87_Class_SNaN) : PUniform (FP87.Atan x y : PAction _) := by
  unfold FP87.Atan
  simp only [classify_eq,pliftM_ok_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,pliftM_ok_bind,setExpPartial_eq,setSignPartial_eq,
      writeExp_ofValue,writeSign_ofValue,expPartial_ofValue,read_ofValue,stdZeroExtend_eq_pure,
      pure_bind]) <;>
    p_rest

theorem PUniform.atanInfinity (_d : DecoderState inst i s) (x y : F80_Type)
    (hx : fp87Class x = .FP87_Class_Infinity) : PUniform (FP87.Atan x y : PAction _) := by
  unfold FP87.Atan
  simp only [classify_eq,pliftM_ok_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,pliftM_ok_bind,setExpPartial_eq,setSignPartial_eq,
      writeExp_ofValue,writeSign_ofValue,expPartial_ofValue,read_ofValue,stdZeroExtend_eq_pure,
      pure_bind]) <;>
    p_rest

theorem PUniform.atanZero (_d : DecoderState inst i s) (x y : F80_Type)
    (hx : fp87Class x = .FP87_Class_Zero) : PUniform (FP87.Atan x y : PAction _) := by
  unfold FP87.Atan
  simp only [classify_eq,pliftM_ok_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,pliftM_ok_bind,setExpPartial_eq,setSignPartial_eq,
      writeExp_ofValue,writeSign_ofValue,expPartial_ofValue,read_ofValue,stdZeroExtend_eq_pure,
      pure_bind]) <;>
    p_rest

theorem PUniform.atanDenormal (d : DecoderState inst i s) (x y : F80_Type)
    (hx : fp87Class x = .FP87_Class_Denormal) : PUniform (FP87.Atan x y : PAction _) := by
  unfold FP87.Atan
  simp only [classify_eq,pliftM_ok_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,pliftM_ok_bind,setExpPartial_eq,setSignPartial_eq,
      writeExp_ofValue,writeSign_ofValue,expPartial_ofValue,read_ofValue,stdZeroExtend_eq_pure,
      pure_bind]) <;>
    p_rest

theorem PUniform.atanAll (d : DecoderState inst i s) (x y : F80_Type) :
    PUniform (FP87.Atan x y : PAction _) := by
  rcases hx : fp87Class x
  · exact PUniform.atanUnsupported d x y hx
  · exact PUniform.atanQNaN d x y hx
  · exact PUniform.atanSNaN d x y hx
  · exact PUniform.atanNormal d x y hx
  · exact PUniform.atanInfinity d x y hx
  · exact PUniform.atanZero d x y hx
  · exact PUniform.atanDenormal d x y hx

theorem PUniform.mulLog2Unsupported (d : DecoderState inst i s) (x y : F80_Type)
    (hx : fp87Class x = .FP87_Class_Unsupported) : PUniform (FP87.Log2_Multiply x y : PAction _) := by
  have _ := d
  unfold FP87.Log2_Multiply
  simp only [classify_eq,pliftM_ok_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,pliftM_ok_bind,setExpPartial_eq,setSignPartial_eq,
      writeExp_ofValue,writeSign_ofValue,expPartial_ofValue,read_ofValue,stdZeroExtend_eq_pure,
      pure_bind]) <;>
    p_rest

theorem PUniform.mulLog2QNaN (d : DecoderState inst i s) (x y : F80_Type)
    (hx : fp87Class x = .FP87_Class_QNaN) : PUniform (FP87.Log2_Multiply x y : PAction _) := by
  have _ := d
  unfold FP87.Log2_Multiply
  simp only [classify_eq,pliftM_ok_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,pliftM_ok_bind,setExpPartial_eq,setSignPartial_eq,
      writeExp_ofValue,writeSign_ofValue,expPartial_ofValue,read_ofValue,stdZeroExtend_eq_pure,
      pure_bind]) <;>
    p_rest

theorem PUniform.mulLog2SNaN (d : DecoderState inst i s) (x y : F80_Type)
    (hx : fp87Class x = .FP87_Class_SNaN) : PUniform (FP87.Log2_Multiply x y : PAction _) := by
  have _ := d
  unfold FP87.Log2_Multiply
  simp only [classify_eq,pliftM_ok_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,pliftM_ok_bind,setExpPartial_eq,setSignPartial_eq,
      writeExp_ofValue,writeSign_ofValue,expPartial_ofValue,read_ofValue,stdZeroExtend_eq_pure,
      pure_bind]) <;>
    p_rest

theorem PUniform.mulLog2Normal (d : DecoderState inst i s) (x y : F80_Type)
    (hx : fp87Class x = .FP87_Class_Normal) : PUniform (FP87.Log2_Multiply x y : PAction _) := by
  have _ := d
  unfold FP87.Log2_Multiply
  simp only [classify_eq,pliftM_ok_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,pliftM_ok_bind,setExpPartial_eq,setSignPartial_eq,
      writeExp_ofValue,writeSign_ofValue,expPartial_ofValue,read_ofValue,stdZeroExtend_eq_pure,
      pure_bind]) <;>
    p_rest

theorem PUniform.mulLog2Infinity (d : DecoderState inst i s) (x y : F80_Type)
    (hx : fp87Class x = .FP87_Class_Infinity) : PUniform (FP87.Log2_Multiply x y : PAction _) := by
  have _ := d
  unfold FP87.Log2_Multiply
  simp only [classify_eq,pliftM_ok_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,pliftM_ok_bind,setExpPartial_eq,setSignPartial_eq,
      writeExp_ofValue,writeSign_ofValue,expPartial_ofValue,read_ofValue,stdZeroExtend_eq_pure,
      pure_bind]) <;>
    p_rest

theorem PUniform.mulLog2Zero (d : DecoderState inst i s) (x y : F80_Type)
    (hx : fp87Class x = .FP87_Class_Zero) : PUniform (FP87.Log2_Multiply x y : PAction _) := by
  have _ := d
  unfold FP87.Log2_Multiply
  simp only [classify_eq,pliftM_ok_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,pliftM_ok_bind,setExpPartial_eq,setSignPartial_eq,
      writeExp_ofValue,writeSign_ofValue,expPartial_ofValue,read_ofValue,stdZeroExtend_eq_pure,
      pure_bind]) <;>
    p_rest

theorem PUniform.mulLog2Denormal (d : DecoderState inst i s) (x y : F80_Type)
    (hx : fp87Class x = .FP87_Class_Denormal) : PUniform (FP87.Log2_Multiply x y : PAction _) := by
  have _ := d
  unfold FP87.Log2_Multiply
  simp only [classify_eq,pliftM_ok_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,pliftM_ok_bind,setExpPartial_eq,setSignPartial_eq,
      writeExp_ofValue,writeSign_ofValue,expPartial_ofValue,read_ofValue,stdZeroExtend_eq_pure,
      pure_bind]) <;>
    p_rest

theorem PUniform.mulLog2All (d : DecoderState inst i s) (x y : F80_Type) :
    PUniform (FP87.Log2_Multiply x y : PAction _) := by
  rcases hx : fp87Class x
  · exact PUniform.mulLog2Unsupported d x y hx
  · exact PUniform.mulLog2QNaN d x y hx
  · exact PUniform.mulLog2SNaN d x y hx
  · exact PUniform.mulLog2Normal d x y hx
  · exact PUniform.mulLog2Infinity d x y hx
  · exact PUniform.mulLog2Zero d x y hx
  · exact PUniform.mulLog2Denormal d x y hx

theorem PUniform.mulLog2p1Unsupported (d : DecoderState inst i s) (x y : F80_Type)
    (hx : fp87Class x = .FP87_Class_Unsupported) : PUniform (FP87.Log2_Add_Multiply x y : PAction _) := by
  have _ := d
  unfold FP87.Log2_Add_Multiply
  simp only [classify_eq,pliftM_ok_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,pliftM_ok_bind,setExpPartial_eq,setSignPartial_eq,
      writeExp_ofValue,writeSign_ofValue,expPartial_ofValue,read_ofValue,stdZeroExtend_eq_pure,
      pure_bind]) <;>
    p_rest

theorem PUniform.mulLog2p1QNaN (d : DecoderState inst i s) (x y : F80_Type)
    (hx : fp87Class x = .FP87_Class_QNaN) : PUniform (FP87.Log2_Add_Multiply x y : PAction _) := by
  have _ := d
  unfold FP87.Log2_Add_Multiply
  simp only [classify_eq,pliftM_ok_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,pliftM_ok_bind,setExpPartial_eq,setSignPartial_eq,
      writeExp_ofValue,writeSign_ofValue,expPartial_ofValue,read_ofValue,stdZeroExtend_eq_pure,
      pure_bind]) <;>
    p_rest

theorem PUniform.mulLog2p1SNaN (d : DecoderState inst i s) (x y : F80_Type)
    (hx : fp87Class x = .FP87_Class_SNaN) : PUniform (FP87.Log2_Add_Multiply x y : PAction _) := by
  have _ := d
  unfold FP87.Log2_Add_Multiply
  simp only [classify_eq,pliftM_ok_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,pliftM_ok_bind,setExpPartial_eq,setSignPartial_eq,
      writeExp_ofValue,writeSign_ofValue,expPartial_ofValue,read_ofValue,stdZeroExtend_eq_pure,
      pure_bind]) <;>
    p_rest

theorem PUniform.mulLog2p1Normal (d : DecoderState inst i s) (x y : F80_Type)
    (hx : fp87Class x = .FP87_Class_Normal) : PUniform (FP87.Log2_Add_Multiply x y : PAction _) := by
  have _ := d
  unfold FP87.Log2_Add_Multiply
  simp only [classify_eq,pliftM_ok_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,pliftM_ok_bind,setExpPartial_eq,setSignPartial_eq,
      writeExp_ofValue,writeSign_ofValue,expPartial_ofValue,read_ofValue,stdZeroExtend_eq_pure,
      pure_bind]) <;>
    p_rest

theorem PUniform.mulLog2p1Infinity (d : DecoderState inst i s) (x y : F80_Type)
    (hx : fp87Class x = .FP87_Class_Infinity) : PUniform (FP87.Log2_Add_Multiply x y : PAction _) := by
  have _ := d
  unfold FP87.Log2_Add_Multiply
  simp only [classify_eq,pliftM_ok_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,pliftM_ok_bind,setExpPartial_eq,setSignPartial_eq,
      writeExp_ofValue,writeSign_ofValue,expPartial_ofValue,read_ofValue,stdZeroExtend_eq_pure,
      pure_bind]) <;>
    p_rest

theorem PUniform.mulLog2p1Zero (d : DecoderState inst i s) (x y : F80_Type)
    (hx : fp87Class x = .FP87_Class_Zero) : PUniform (FP87.Log2_Add_Multiply x y : PAction _) := by
  have _ := d
  unfold FP87.Log2_Add_Multiply
  simp only [classify_eq,pliftM_ok_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,pliftM_ok_bind,setExpPartial_eq,setSignPartial_eq,
      writeExp_ofValue,writeSign_ofValue,expPartial_ofValue,read_ofValue,stdZeroExtend_eq_pure,
      pure_bind]) <;>
    p_rest

theorem PUniform.mulLog2p1Denormal (d : DecoderState inst i s) (x y : F80_Type)
    (hx : fp87Class x = .FP87_Class_Denormal) : PUniform (FP87.Log2_Add_Multiply x y : PAction _) := by
  have _ := d
  unfold FP87.Log2_Add_Multiply
  simp only [classify_eq,pliftM_ok_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,pliftM_ok_bind,setExpPartial_eq,setSignPartial_eq,
      writeExp_ofValue,writeSign_ofValue,expPartial_ofValue,read_ofValue,stdZeroExtend_eq_pure,
      pure_bind]) <;>
    p_rest

theorem PUniform.mulLog2p1All (d : DecoderState inst i s) (x y : F80_Type) :
    PUniform (FP87.Log2_Add_Multiply x y : PAction _) := by
  rcases hx : fp87Class x
  · exact PUniform.mulLog2p1Unsupported d x y hx
  · exact PUniform.mulLog2p1QNaN d x y hx
  · exact PUniform.mulLog2p1SNaN d x y hx
  · exact PUniform.mulLog2p1Normal d x y hx
  · exact PUniform.mulLog2p1Infinity d x y hx
  · exact PUniform.mulLog2p1Zero d x y hx
  · exact PUniform.mulLog2p1Denormal d x y hx

end Kernel.Proofs.Direct.UserInstr.X87Odd
