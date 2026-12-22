import Harness.Proofs.WitnessEntryWalk

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Witness.Entry

open X86 X86.Machine X86.Helpers X86Proofs Harness.Spec.Runtime Low
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Statement
open scoped X86.Runtime.Syntax

structure Registers {σ : Type} (s : X86.State σ) : Prop where
  cr0 : s.CR0 = 0x80010033
  pat : s.IA32_PAT = c6iMetalPat
  enable : s.IA32_MTRR_DEF_TYPE = c6iMetalMtrrDefType
  ranges : s.MTRR_Base = c6iMetalMtrrBase
  masks : s.MTRR_Mask = c6iMetalMtrrMask

def parameters (s : Cpu) (pa : Int) (atom : Bool) : Memory_Type_Inputs :=
  ⟨0x508,s.IA32_MTRR_DEF_TYPE,s.IA32_PAT,s.MTRR_Fixed,s.MTRR_Base,s.MTRR_Mask,pa,
    s.CR0,atom,true,true,s.IA32_SMRR_PHYSBASE,s.IA32_SMRR_PHYSMASK,s.«SMM::In_SMM»⟩

theorem writeBack {s : Cpu} (h : Registers s) {pa : Int}
    (lo : 46 ≤ pa) (hi : pa ≤ 52) (atom : Bool) :
    Emulate_Get_Memory_Type (parameters s pa atom) base 0 =
      .ok ⟨false,.Memory_Type_Write_Back⟩ := by
  have widths : pa = 46 ∨ pa = 47 ∨ pa = 48 ∨ pa = 49 ∨ pa = 50 ∨ pa = 51 ∨ pa = 52 := by omega
  have slot : Emulate_Memory.MTRR_Type (parameters s pa atom) base =
      .ok .Memory_Type_Write_Back := by
    have both : (true and true) = true := rfl
    have no : ∀ b : Bool, (false and b) = false := fun b => by cases b <;> rfl
    have pow : (Runtime.Power2 pa : Except (Runtime.Error Empty) Int) =
        .ok ((2 : Int) ^ pa.toNat) := by
      rcases widths with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    unfold Emulate_Memory.MTRR_Type
    simp [parameters,h.enable,h.ranges,h.masks,c6iMetalMtrrDefType,
      x86_runtime,bind,Except.bind,pure,Except.pure,Std.Integer.Exp,
      Std.Integer.Power2,Runtime.assert,pow,show (12 : Int) ≤ pa by omega,hi,both,no,
      Runtime.Array.get]
    simp [List.range,List.range.loop,List.forIn_cons,List.forIn_nil,c6iMetalMtrrBase,
      c6iMetalMtrrMask,no]
    rcases widths with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  unfold Emulate_Get_Memory_Type Emulate_Memory.Normal_Type
  rw [slot]
  simp only [parameters,h.cr0,h.enable,h.pat]
  rcases widths with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end JobChannel.HTTPS.Agent.Witness.Entry
