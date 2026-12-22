import Kernel.Proofs.UserInstrX87OddScale
import Kernel.Proofs.UserInstrX87OddD9Binary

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

set_option hygiene false in
local macro "scale_rest" : tactic => `(tactic| (
  repeat' first
  | with_reducible exact Uniform.scaleNumber _ _
  | (with_reducible refine Uniform.getThen _ (fun _ _ => ?_) (fun _ => ?_)); rfl
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.zeroOk (by decide)
  | with_reducible exact Uniform.readOf _ (by decide)
  | exact Uniform.liftOk ⟨_,rfl⟩
  | dsimp only
  | split))

theorem Uniform.scaleUnsupported (x y : F80_Type) (hx : fp87Class x = .FP87_Class_Unsupported) :
    Uniform (FP87.Scale x y : Action _) := by
  unfold FP87.Scale
  simp only [classify_eq,liftM_ok,pure_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,liftM_ok,read_ofValue,pure_bind]) <;>
    scale_rest

theorem Uniform.scaleQNaN (x y : F80_Type) (hx : fp87Class x = .FP87_Class_QNaN) :
    Uniform (FP87.Scale x y : Action _) := by
  unfold FP87.Scale
  simp only [classify_eq,liftM_ok,pure_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,liftM_ok,read_ofValue,pure_bind]) <;>
    scale_rest

theorem Uniform.scaleSNaN (x y : F80_Type) (hx : fp87Class x = .FP87_Class_SNaN) :
    Uniform (FP87.Scale x y : Action _) := by
  unfold FP87.Scale
  simp only [classify_eq,liftM_ok,pure_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,liftM_ok,read_ofValue,pure_bind]) <;>
    scale_rest

theorem Uniform.scaleNormal (x y : F80_Type) (hx : fp87Class x = .FP87_Class_Normal) :
    Uniform (FP87.Scale x y : Action _) := by
  unfold FP87.Scale
  simp only [classify_eq,liftM_ok,pure_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,liftM_ok,read_ofValue,pure_bind]) <;>
    scale_rest

theorem Uniform.scaleInfinity (x y : F80_Type) (hx : fp87Class x = .FP87_Class_Infinity) :
    Uniform (FP87.Scale x y : Action _) := by
  unfold FP87.Scale
  simp only [classify_eq,liftM_ok,pure_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,liftM_ok,read_ofValue,pure_bind]) <;>
    scale_rest

theorem Uniform.scaleZero (x y : F80_Type) (hx : fp87Class x = .FP87_Class_Zero) :
    Uniform (FP87.Scale x y : Action _) := by
  unfold FP87.Scale
  simp only [classify_eq,liftM_ok,pure_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,liftM_ok,read_ofValue,pure_bind]) <;>
    scale_rest

theorem Uniform.scaleDenormal (x y : F80_Type) (hx : fp87Class x = .FP87_Class_Denormal) :
    Uniform (FP87.Scale x y : Action _) := by
  unfold FP87.Scale
  simp only [classify_eq,liftM_ok,pure_bind,hx]
  rcases hy : fp87Class y <;>
    (try simp (disch := first | assumption | decide) only [quiet_snan,quiet_qnan,nan_qq,nan_qs,
      nan_sq,nan_ss,quiet_nan_ss,liftM_ok,read_ofValue,pure_bind]) <;>
    scale_rest

theorem Uniform.scaleAll (x y : F80_Type) : Uniform (FP87.Scale x y : Action _) := by
  rcases hx : fp87Class x
  · exact Uniform.scaleUnsupported x y hx
  · exact Uniform.scaleQNaN x y hx
  · exact Uniform.scaleSNaN x y hx
  · exact Uniform.scaleNormal x y hx
  · exact Uniform.scaleInfinity x y hx
  · exact Uniform.scaleZero x y hx
  · exact Uniform.scaleDenormal x y hx

variable [inst : Bindings]

set_option hygiene false in
local macro "x87_rest" : tactic => `(tactic| (
  (try unfold FP87_Status.setSF)
  (try unfold FP87_Status.setC0)
  (try unfold FP87_Status.setC1)
  (try unfold FP87_Status.setC2)
  (try unfold FP87_Status.setC3)
  repeat' first
  | with_reducible exact Uniform.recordAny env _ _
  | with_reducible exact Uniform.scaleAll _ _
  | (with_reducible refine Uniform.getThen _ (fun _ _ => ?_) (fun _ => ?_)); rfl
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.pop
  | with_reducible exact Uniform.fswBit _ _
  | with_reducible exact Uniform.process _
  | with_reducible exact Uniform.unspecified 1 (by decide)
  | with_reducible exact Uniform.writeSTi 0 (by decide) _
  | with_reducible exact Uniform.empty 0 (by decide)
  | with_reducible exact Uniform.empty 1 (by decide)
  | with_reducible exact Uniform.indefinite
  | with_reducible exact Uniform.unmasked _
  | with_reducible exact Uniform.zeroOk (by decide)
  | with_reducible exact Uniform.readOf _ (by decide)
  | exact Uniform.liftOk ⟨_,rfl⟩
  | dsimp only
  | split))

theorem Sets.fscale (env : Walk.PlatformControls inst) (ip : Addr) (c : Instruction_Context)
    (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) :
    Sets ip (Instructions.FSCALE ip c m r b op) := by
  unfold Instructions.FSCALE Instructions.Operations.FSCALE
  apply Sets.guard c
  refine Uniform.checkPending.thenSets (fun _ => ?_)
  refine (Uniform.readSTi 0 (by decide)).thenSets (fun _ => ?_)
  refine (Uniform.readSTi 1 (by decide)).thenSets (fun _ => ?_)
  refine (Sets.next ip).thenUniform (fun _ => ?_)
  x87_rest

end Kernel.Proofs.Direct.UserInstr.X87Odd
