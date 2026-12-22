import Harness.Proofs.Window.Access

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Startup.Virtual
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree JobChannel.Startup.Window
open X86.Machine.Bindings.PhysicalAccess
variable {a : Home} {live : Present}

open Harness.Proofs.KernelSupport.PagingFixture (platform seed)
local instance : Bindings := platform
open scoped X86.Runtime.Syntax

private def inputs : Memory_Type_Inputs where
  IA32_MTRRCAP := 0
  IA32_MTRR_DEF_TYPE := 0x806
  IA32_PAT := 0x0606060606060606
  MTRR_Fixed := Vector.replicate 11 0
  MTRR_Base := Vector.replicate 256 0
  MTRR_Mask := Vector.replicate 256 0
  Memory_Physical_Address_Bits := 52
  CR0 := 0x80010011
  Processor_Is_Atom := false
  CPUID_MTRR := true
  CPUID_PAT := true
  IA32_SMRR_PHYSBASE := 0
  IA32_SMRR_PHYSMASK := 0
  In_SMM := false

private theorem values :
    (Emulate_Memory.Read_Type_Inputs : Runtime.SpecM Empty RamState _).run seed =
      (.ok inputs,seed) := by kernel_rfl

private theorem mask (pa : Address) (low : pa.toNat < 2^52) :
    ((pa &&& ~~~BitVec.ofInt 64 ((2 : Int)^52 - 1)) == 0#64) = true := by
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show ((2 : Int)^52 - 1) = ((2^52 - 1 : Nat) : Int) by decide, BitVec.ofInt_natCast]
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and,BitVec.getLsbD_ofNat]
  by_cases h : i < 52
  · simp only [Nat.testBit_two_pow_sub_one,h,decide_true]
    simp
  · have top : pa.getLsbD i = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le low (Nat.pow_le_pow_right (by decide) (by omega : 52 ≤ i)))
    simp [top]

private theorem select (pa : Address) (low : pa.toNat < 2^52) (pat : BitVec 3) :
    Emulate_Get_Memory_Type inputs pa pat = .ok ⟨false,.Memory_Type_Write_Back⟩ := by
  have hmask : (pa &&& 18442240474082181120#64) = 0#64 := beq_iff_eq.mp (mask pa low)
  have hpow : (Runtime.Power2 (52 : Int) : Except (Runtime.Error Empty) Int) =
      .ok ((2 : Int)^52) := by kernel_rfl
  have clear : ∀ b : Bool, (b and false) = false := fun b => by cases b <;> rfl
  have hm : Emulate_Memory.MTRR_Type inputs pa = .ok .Memory_Type_Write_Back := by
    unfold Emulate_Memory.MTRR_Type
    simp [inputs,x86_runtime,bind,Except.bind,pure,Except.pure,Std.Integer.Exp,Std.Integer.Power2,
      Runtime.assert,hpow,hmask,clear]
    rfl
  have normal : Emulate_Memory.Normal_Type inputs pa pat = .ok .Memory_Type_Write_Back := by
    unfold Emulate_Memory.Normal_Type
    rw [hm]
    have all : ∀ i : BitVec 3, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
        i = 5 ∨ i = 6 ∨ i = 7 := by decide
    rcases all pat with h | h | h | h | h | h | h | h <;> rw [h] <;> rfl
  have hsmrr : Emulate_Memory.SMRR_Matches 0#64 0#64 0#64 pa = .ok false := rfl
  unfold Emulate_Get_Memory_Type
  rw [normal]
  simp [inputs,x86_runtime,bind,Except.bind,pure,Except.pure,Std.Integer.Exp,Std.Integer.Power2,
    Runtime.assert,hpow,hmask,hsmrr]
  rfl

theorem write_back (pa : Address) (low : pa.toNat < 2^52) (pat : BitVec 3) :
    (Get_Memory_Type pa pat).run seed = (.ok .Memory_Type_Write_Back,seed) := by
  apply (getMemoryType_readOnly _ _).run_of_result
  unfold Get_Memory_Type
  rw [specM_bind_run _ _ values]
  change ((Resolve_Memory_Type inputs pa pat).run seed).1 = _
  unfold Resolve_Memory_Type
  rw [select pa low pat]
  rfl

end JobChannel.Startup.Virtual
