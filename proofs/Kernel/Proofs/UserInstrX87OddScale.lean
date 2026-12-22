import Kernel.Proofs.UserInstrX87OddD9Register
import Kernel.Proofs.UserInstrX87OddToFloat

namespace Kernel.Proofs.Direct.UserInstr.X87Odd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Fx
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

theorem clz64 (x : BitVec 64) :
    Std.Bits.Count_Leading_Zero_Bits (size := 64) x = .ok (leadingZeros x : Int) :=
  countLeadingZeroBits_run 64 x

theorem Uniform.shl64 (x : Runtime.Bits 64) (k : Nat) :
    Uniform (liftM (Std.Bits.Shift_Left_Logical (size := 64) x (k : Int)) :
      Action (Runtime.Bits 64)) :=
  Uniform.lift (shiftLeftLogical_run x k (by decide))

theorem Uniform.scaleNumber (x y : BitVec 80) :
    Uniform (FP87.Scale_Number x y : Action _) := by
  unfold FP87.Scale_Number FP87_Control.OM FP87_Control.UM FP87.Is_Round_Up
  simp only [clz64,liftM_ok,pure_bind]
  repeat' first
  | (with_reducible refine Uniform.getThen _ (fun _ _ => ?_) (fun _ => ?_)); rfl
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.assertOk (by decide)
  | with_reducible exact Uniform.zeroOk (by decide)
  | with_reducible exact Uniform.allOnesOk (by decide)
  | with_reducible exact Uniform.shl64 _ _
  | with_reducible exact Uniform.read (fun s => fp87ControlRC_run s) (fun _ _ => rfl)
  | with_reducible exact Uniform.lift (stdIsZero_eq_ok _ (by decide))
  | with_reducible exact Uniform.lift (bit_eq _)
  | with_reducible exact Uniform.reqLow _ (by decide) (by decide) (by decide) (by decide)
  | with_reducible exact Uniform.reqIncl _ (by decide) (by decide) (by decide)
  | with_reducible exact Uniform.reqLowInt _ (by decide) (by decide)
  | with_reducible exact Uniform.roundMode
  | (with_reducible refine Uniform.srl64 _ _ ?_); intro
    (try simp only [decide_eq_true_eq,unsigned_eq] at *); omega
  | (with_reducible refine Uniform.reqLow _ ?_ ?_ ?_ ?_) <;>
    ((try simp only [decide_eq_true_eq,unsigned_eq] at *); omega)
  | (with_reducible refine Uniform.reqIncl _ ?_ ?_ ?_) <;>
    ((try simp only [decide_eq_true_eq,unsigned_eq] at *); omega)
  | (with_reducible refine Uniform.lift (stdIsZero_eq_ok _ ?_)) <;>
    ((try simp only [decide_eq_true_eq,unsigned_eq] at *); omega)
  | exact Uniform.liftOk ⟨_,rfl⟩
  | dsimp only
  | split

end Kernel.Proofs.Direct.UserInstr.X87Odd
