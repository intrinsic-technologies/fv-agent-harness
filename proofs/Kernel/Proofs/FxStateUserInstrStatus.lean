import Kernel.Proofs.FxStateUserInstrInfo
import X86Proofs.Instructions.Branch.Cond

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 240000
set_option backward.isDefEq.lazyWhnfCore false

theorem Uniform.fswBit (j : Nat) (v : BitVec 1) :
    Uniform (_root_.modify fun s => {s with FP87_Status := Runtime.setSlice s.FP87_Status j 1 v}) :=
  Uniform.modify _ (fun _ => ⟨rfl,rfl,.refl _,id⟩) (fun _ _ => rfl)

theorem Uniform.top : Uniform FP87_Status.TOP :=
  Uniform.read fp87StatusTOP_run (fun _ _ => rfl)

theorem Uniform.flags : Uniform FP87_Status.Exception_Flags :=
  Uniform.read fp87StatusFlags_run (fun _ _ => rfl)

theorem Uniform.masks : Uniform FP87_Control.Exception_Masks :=
  Uniform.read fp87ControlMasks_run (fun _ _ => rfl)

theorem Uniform.im : Uniform FP87_Control.IM :=
  Uniform.read fp87ControlIM_run (fun _ _ => rfl)

theorem Uniform.cond (cc : BitVec 4) : Uniform (Condition_Holds cc) :=
  Uniform.read (fun s => conditionHolds_run s cc) (fun _ _ => rfl)

theorem Uniform.getFP (i : BitVec 3) : Uniform (FP87.get (Runtime.Unsigned i)) :=
  Uniform.read (fun s => fp87Get_run s _ i rfl) (fun _ _ => rfl)

theorem Uniform.st (k : Int) (lt : k < 8) : Uniform (X86.Helpers.ST k) := by
  unfold X86.Helpers.ST
  simp only [assert_of_true (decide_eq_true lt),pure_bind,
    stdAddInt_eq_ok _ _ (by decide : (0 : Int) ≤ 3),liftM_ok]
  refine Uniform.top.bind (fun _ => ?_)
  refine Uniform.getThen _ (fun _ _ => rfl) ?_
  intro s
  refine Uniform.ite _ (fun _ => ?_) (fun _ => Uniform.getFP _)
  exact (Uniform.fswBit 6 1).bind (fun _ => Uniform.getFP _)

theorem Uniform.unmasked (f : BitVec 6) :
    Uniform (FP87.Is_Unmasked_Pre_Computation_Exception f) := by
  unfold FP87.Is_Unmasked_Pre_Computation_Exception
  refine Uniform.masks.bind (fun _ => ?_)
  simp only [stdIsZero_eq_ok _ (by decide : (0 : Int) ≤ 3),liftM_ok,pure_bind]
  exact Uniform.pure _

theorem Uniform.indefinite : Uniform (liftM FP87.QNaN_Indefinite) :=
  Uniform.lift (show FP87.QNaN_Indefinite = .ok 0xffffc000000000000000#80 from rfl)

end Kernel.Proofs.Direct.UserInstr.Fx
