import Harness.Proofs.WitnessEntryCache

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.BootInduct

open X86 X86.Machine X86.Helpers X86Proofs Harness.Spec.Runtime Low
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Statement Witness.Entry
open scoped X86.Runtime.Syntax

def RamAddress (a : Word) : Prop :=
  (0x100000 ≤ a.toNat ∧ a.toNat < 0x80000000) ∨
  (0x100000000 ≤ a.toNat ∧ a.toNat < 0x8000000000)

namespace RamAddress
variable {a : Word}

private theorem low (h : RamAddress a) : (a &&& 0x7fffffffff#64) = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,show (0x7fffffffff#64).toNat = 2^39 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt]
  unfold RamAddress at h
  omega

private theorem compare0 (h : RamAddress a) : (a &&& 0x3f8000000000#64) = 0 := by
  rw [← h.low,BitVec.and_assoc]
  exact BitVec.and_zero

private theorem compare1 (h : RamAddress a) : (a &&& 0x3fff80000000#64) ≠ 0x80000000#64 := by
  intro eq
  have cut := congrArg (fun w : Word => w.extractLsb' 31 15) eq
  rw [BitVec.extractLsb'_and] at cut
  change a.extractLsb' 31 15 &&& BitVec.allOnes 15 = 1#15 at cut
  rw [BitVec.and_allOnes] at cut
  have n := congrArg BitVec.toNat cut
  change (a.toNat >>> 31) % 2^15 = 1 at n
  rw [Nat.shiftRight_eq_div_pow] at n
  unfold RamAddress at h
  omega

private theorem representable (h : RamAddress a) {pa : Int} (lo : 46 ≤ pa) (hi : pa ≤ 52) :
    a &&& ~~~BitVec.ofInt 64 ((2 : Int) ^ pa.toNat - 1) = 0#64 := by
  have widths : pa = 46 ∨ pa = 47 ∨ pa = 48 ∨ pa = 49 ∨ pa = 50 ∨ pa = 51 ∨ pa = 52 := by omega
  rw [← h.low,BitVec.and_assoc]
  rcases widths with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact BitVec.and_zero

theorem mtrr (h : RamAddress a) {s : Cpu} (r : Registers s) {pa : Int}
    (lo : 46 ≤ pa) (hi : pa ≤ 52) (atom : Bool) :
    Emulate_Memory.MTRR_Type (parameters s pa atom) a = .ok .Memory_Type_Write_Back := by
  have widths : pa = 46 ∨ pa = 47 ∨ pa = 48 ∨ pa = 49 ∨ pa = 50 ∨ pa = 51 ∨ pa = 52 := by omega
  have both : (true and true) = true := rfl
  have no : ∀ b : Bool, (false and b) = false := fun b => by cases b <;> rfl
  have pow : (Runtime.Power2 pa : Except (Runtime.Error Empty) Int) =
      .ok ((2 : Int) ^ pa.toNat) := by
    rcases widths with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have high : ¬ (a.toNat : Int) < 1048576 := by unfold RamAddress at h; omega
  unfold Emulate_Memory.MTRR_Type
  simp [parameters,r.enable,r.ranges,r.masks,c6iMetalMtrrDefType,
    x86_runtime,bind,Except.bind,pure,Except.pure,Std.Integer.Exp,high,h.representable lo hi,
    Std.Integer.Power2,Runtime.assert,pow,show (12 : Int) ≤ pa by omega,hi,both,no,
    Runtime.Array.get]
  simp [List.range,List.range.loop,List.forIn_cons,List.forIn_nil,c6iMetalMtrrBase,
    c6iMetalMtrrMask,no]
  have m0 : (0x3f8000000800#64 &&& BitVec.ofInt 64 (2 ^ pa.toNat - 1) &&& 0xfffffffffffff000#64) =
      0x3f8000000000#64 := by
    rcases widths with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have m1 : (0x3fff80000800#64 &&& BitVec.ofInt 64 (2 ^ pa.toNat - 1) &&& 0xfffffffffffff000#64) =
      0x3fff80000000#64 := by
    rcases widths with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have miss : ((a &&& 0x3fff80000000#64) == 0x80000000#64) = false :=
    beq_eq_false_iff_ne.mpr h.compare1
  simp only [m0,m1,h.compare0,BitVec.reduceAnd,miss]
  rfl

theorem select (h : RamAddress a) {s : Cpu} (r : Registers s) {pa : Int}
    (lo : 46 ≤ pa) (hi : pa ≤ 52) (atom : Bool) :
    Emulate_Get_Memory_Type (parameters s pa atom) a 0 =
      .ok ⟨false,.Memory_Type_Write_Back⟩ := by
  have both : (true and true) = true := rfl
  have no : ∀ b : Bool, (false and b) = false := fun b => by cases b <;> rfl
  have pow : (Runtime.Power2 pa : Except (Runtime.Error Empty) Int) =
      .ok ((2 : Int) ^ pa.toNat) := by
    have widths : pa = 46 ∨ pa = 47 ∨ pa = 48 ∨ pa = 49 ∨ pa = 50 ∨ pa = 51 ∨ pa = 52 := by omega
    rcases widths with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have normal : Emulate_Memory.Normal_Type (parameters s pa atom) a 0 = .ok .Memory_Type_Write_Back := by
    unfold Emulate_Memory.Normal_Type
    rw [h.mtrr r lo hi]
    simp only [parameters,r.enable,r.pat]
    rfl
  unfold Emulate_Get_Memory_Type
  rw [normal]
  simp [parameters,r.cr0,x86_runtime,bind,Except.bind,pure,Except.pure,Std.Integer.Exp,
    Std.Integer.Power2,Runtime.assert,pow,show (12 : Int) ≤ pa by omega,hi,both,no,
    h.representable lo hi]
  rfl
end RamAddress

end JobChannel.HTTPS.Agent.BootInduct
