import Kernel.Proofs.UserInstrX87OddDBMemory

namespace Kernel.Proofs.Direct.UserInstr.X87Odd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Fx
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

theorem Uniform.reqLow {n : Nat} (x : BitVec n) {lo width : Int} (hlo : 0 ≤ lo) (hw : 0 ≤ width)
    (hlt : lo ≤ n - 1) (hle : width ≤ n - lo) :
    Uniform (Runtime.requireSliceLow x lo width : Action (Runtime.Bits width)) :=
  Uniform.value (fun _ => by rw [requireSliceLow_bitVec_eq_pure x hlo hw hlt hle]; rfl)

theorem Uniform.reqIncl {n : Nat} (x : BitVec n) {hi lo : Int} (hlo : 0 ≤ lo) (hw : lo ≤ hi + 1)
    (hhi : hi ≤ n - 1) :
    Uniform (Runtime.requireSliceInclusive x hi lo : Action (Runtime.Bits (hi - lo + 1))) :=
  Uniform.value (fun _ => by rw [requireSliceInclusive_bitVec_eq_pure x hlo hw hhi]; rfl)

theorem Uniform.allOnesOk {m : Int} (h : 0 ≤ m) :
    Uniform (Std.Bits.All_Ones m : Action (Runtime.Bits m)) :=
  Uniform.value (fun _ => by rw [stdAllOnes_eq_pure h]; rfl)

theorem Uniform.reqLowInt (x : Int) {lo width : Int} (hlo : 0 ≤ lo) (hw : 0 ≤ width) :
    Uniform (Runtime.requireSliceLow x lo width : Action (Runtime.Bits width)) :=
  Uniform.value (fun _ => by rw [requireSliceLow_int_eq_pure x hlo hw]; rfl)

theorem Uniform.unmaskedExc (e m : BitVec 6) :
    Uniform (liftM (FP87.Is_Unmasked_Exception e m) : Action Bool) := by
  have h : ∃ v, FP87.Is_Unmasked_Exception e m = .ok v := by
    unfold FP87.Is_Unmasked_Exception
    simp only [stdIsZero_eq_ok _ (show (0 : Int) ≤ 6 by decide)]
    exact ⟨_,rfl⟩
  obtain ⟨v,hv⟩ := h
  exact Uniform.lift hv

theorem Uniform.allOnesTest {m : Int} (x : Runtime.Bits m) (h : 0 ≤ m) :
    Uniform (liftM (Std.Bits.Is_All_Ones x) : Action Bool) := by
  have e : Std.Bits.Is_All_Ones x = .ok (x == BitVec.allOnes m.toNat) := by
    unfold Std.Bits.Is_All_Ones
    rw [assert_of_true (decide_eq_true h),stdAllOnes_eq_pure h]
    rfl
  exact Uniform.lift e

theorem Uniform.srl64 (x : Runtime.Bits 64) (amt : Int) (h : amt < 64 → 0 ≤ amt) :
    Uniform (liftM (Std.Bits.Shift_Right_Logical (size := 64) x amt) : Action (Runtime.Bits 64)) := by
  by_cases hs : amt < 64
  · obtain ⟨k,rfl⟩ : ∃ k : Nat, amt = k := ⟨amt.toNat,by have := h hs; omega⟩
    exact Uniform.lift (shiftRightLogical_run x k (by decide))
  · have e : Std.Bits.Shift_Right_Logical (size := 64) x amt = .ok 0 := by
      unfold Std.Bits.Shift_Right_Logical
      rw [assert_of_true (by decide)]
      simp only [hs,decide_false,Bool.false_eq_true,↓reduceIte,pure_bind]
      rw [stdZero_eq_pure (by decide)]
      rfl
    exact Uniform.lift e

theorem Uniform.roundMode : Uniform (FP87.Get_Rounding_Mode : Action Rounding_Mode) := by
  unfold FP87.Get_Rounding_Mode
  refine (Uniform.read (fun s => fp87ControlRC_run s) (fun _ _ => rfl)).bind (fun rc => ?_)
  have h : ∀ v : BitVec 2, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by decide
  rcases h rc with rfl|rfl|rfl|rfl <;> exact Uniform.pure _

theorem Uniform.toFloat64 (x : BitVec 80) : Uniform (FP87.Convert_To_Float x 64 : Action _) := by
  unfold FP87.Convert_To_Float FP87_Control.OM FP87_Control.UM FP87.Is_Round_Up
  repeat' first
  | (with_reducible refine Uniform.getThen _ (fun _ _ => ?_) (fun _ => ?_)); rfl
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.assertOk (by decide)
  | with_reducible exact Uniform.zeroOk (by decide)
  | with_reducible exact Uniform.masks
  | with_reducible exact Uniform.lift (classify_eq _)
  | with_reducible exact Uniform.read (fun s => fp87ControlRC_run s) (fun _ _ => rfl)
  | with_reducible exact Uniform.lift (stdIsZero_eq_ok _ (by decide))
  | with_reducible exact Uniform.lift (bit_eq _)
  | with_reducible exact Uniform.reqLow _ (by decide) (by decide) (by decide) (by decide)
  | with_reducible exact Uniform.reqIncl _ (by decide) (by decide) (by decide)
  | with_reducible exact Uniform.roundMode
  | with_reducible exact Uniform.allOnesOk (by decide)
  | with_reducible exact Uniform.reqLowInt _ (by decide) (by decide)
  | with_reducible exact Uniform.unmaskedExc _ _
  | with_reducible exact Uniform.allOnesTest _ (by decide)
  | (with_reducible refine Uniform.srl64 _ _ ?_); intro
    (try simp only [decide_eq_true_eq,unsigned_eq] at *); omega
  | (with_reducible refine Uniform.reqLow _ ?_ ?_ ?_ ?_) <;>
    ((try simp only [decide_eq_true_eq,unsigned_eq] at *); omega)
  | (with_reducible refine Uniform.reqIncl _ ?_ ?_ ?_) <;>
    ((try simp only [decide_eq_true_eq,unsigned_eq] at *); omega)
  | (with_reducible refine Uniform.lift (stdIsZero_eq_ok _ ?_)) <;>
    ((try simp only [decide_eq_true_eq,unsigned_eq] at *); omega)
  | dsimp only
  | split

end Kernel.Proofs.Direct.UserInstr.X87Odd
