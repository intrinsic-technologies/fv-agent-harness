import Kernel.Proofs.UserInstrX87OddD9Round

namespace Kernel.Proofs.Direct.UserInstr.X87Odd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Fx
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

theorem extractOk (x : BitVec 80) : ∃ v, FP87.Extract x = .ok v := by
  unfold FP87.Extract
  simp (disch := decide) only [stdZero_eq_pure,pure_bind,classify_eq,FloatTotal.ok_bind]
  cases hc : fp87Class x
  case FP87_Class_Denormal =>
    obtain ⟨n1,h1⟩ := fp87Normalize_ok x
    simp (disch := decide) only [h1,stdZeroExtend_eq_pure,pure_bind,FloatTotal.ok_bind]
    refine except_bind_ok (fp87Normalize_ok _) (fun _ => ?_)
    refine except_bind_ok ⟨_,fp87ConvertFromInteger_eq64 _⟩ (fun _ => ?_)
    exact ⟨_,rfl⟩
  case FP87_Class_Normal =>
    simp (disch := decide) only [stdZeroExtend_eq_pure,pure_bind]
    refine except_bind_ok ⟨_,fp87ConvertFromInteger_eq16 _⟩ (fun _ => ?_)
    try dsimp only
    split <;> exact ⟨_,rfl⟩
  case FP87_Class_SNaN =>
    have h : ((fp87Class x == .FP87_Class_SNaN) || (fp87Class x == .FP87_Class_QNaN)) = true := by
      rw [hc]
      rfl
    have hq : FP87.Quietize_NaN x = .ok (F80_Type.setMantissa x
        (F80_Type.Mantissa x ||| (0x4000000000000000 : Runtime.Bits 64))) := by
      simp only [FP87.Quietize_NaN,classify_eq,FloatTotal.ok_bind,pure_bind,assert_of_true h]
      rfl
    simp only [hq,FloatTotal.ok_bind]
    exact ⟨_,rfl⟩
  all_goals exact ⟨_,rfl⟩

set_option hygiene false in
local macro "x87_rest" : tactic => `(tactic| (
  (try unfold FP87_Status.setSF)
  (try unfold FP87_Status.setC0)
  (try unfold FP87_Status.setC1)
  (try unfold FP87_Status.setC2)
  (try unfold FP87_Status.setC3)
  repeat' first
  | with_reducible exact Uniform.recordAny env _ _
  | (with_reducible refine Uniform.getThen _ (fun _ _ => ?_) (fun _ => ?_)); rfl
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.pop
  | with_reducible exact Uniform.push
  | with_reducible exact Uniform.fswBit _ _
  | with_reducible exact Uniform.process _
  | with_reducible exact Uniform.unspecified 1 (by decide)
  | with_reducible exact Uniform.writeSTi 0 (by decide) _
  | with_reducible exact Uniform.writeSTi 1 (by decide) _
  | with_reducible exact Uniform.empty 0 (by decide)
  | with_reducible exact Uniform.empty 7 (by decide)
  | with_reducible exact Uniform.indefinite
  | with_reducible exact Uniform.unmasked _
  | with_reducible exact Uniform.zeroOk (by decide)
  | with_reducible exact Uniform.readOf _ (by decide)
  | with_reducible exact Uniform.read (fun s => fp87ControlRC_run s) (fun _ _ => rfl)
  | exact Uniform.liftOk (extractOk _)
  | exact Uniform.liftOk ⟨_,rfl⟩
  | dsimp only
  | split))

variable [inst : Bindings]

set_option hygiene false in
local macro "reg_form" : tactic => `(tactic| (
  apply Sets.guard c
  refine Uniform.checkPending.thenSets (fun _ => ?_)
  refine (Uniform.readSTi 0 (by decide)).thenSets (fun _ => ?_)
  refine (Sets.next ip).thenUniform (fun _ => ?_)
  x87_rest))

theorem Sets.fxtract (env : Walk.PlatformControls inst) (ip : Addr) (c : Instruction_Context)
    (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) :
    Sets ip (Instructions.FXTRACT ip c m r b op) := by
  unfold Instructions.FXTRACT Instructions.Operations.FXTRACT
  reg_form

end Kernel.Proofs.Direct.UserInstr.X87Odd
