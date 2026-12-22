import Kernel.Proofs.UserAccessEnterCopy
import Kernel.Proofs.UserAccessEnterFinish

namespace Kernel.Proofs.Direct.UserAccess.Enter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open UserInstr.Prefix (SM Variant)
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false
set_option pp.maxSteps 400

variable [inst : Bindings] {s : BusCpu} {i : Fin 16} {n : Nat}

theorem operation (h : Ready inst i s) (size : StackSize n) (alloc : BitVec 16) (level : BitVec 8) :
    StackRun i s (Instructions.Operations.ENTER n 64 alloc level) := by
  have hi : n ≤ 64 := by unfold StackSize at size; omega
  have un : 0 ≤ Runtime.Unsigned level := by rw [unsigned_eq]; omega
  unfold Instructions.Operations.ENTER
  simp only [size.valid,assert_of_true (show ((64 : Int) == 16 || (64 : Int) == 32 ||
    (64 : Int) == 64) = true from rfl),assert_of_true,pure_bind,
    stdPositiveRemainder_eq_pure un (by decide : (0 : Int) < 32)]
  let bp := (Operand.reg 5 : Operand 64).read s
  refine stackGet ?_ (by rintro _ ⟨_,_,_,_,rfl⟩; rfl)
  refine stackStep (stackPtr s) ?_ ?_
  · rintro _ ⟨_,_,_,_,rfl⟩
    exact rsp_run _
  refine stackGet ?_ (by rintro _ ⟨_,_,_,_,rfl⟩; rfl)
  refine stackStep bp ?_ ?_
  · rintro _ ⟨_,_,_,_,rfl⟩
    exact rbp_run _
  refine Pass.finish h (h.push size _ _) ?_
  intro sp t ht
  rw [stdZeroExtend_eq_pure (n := n) (target := 64) _ (by omega),pure_bind]
  split
  · let saved := (Operand.reg 5 : Operand 64).read t
    refine stackStep saved ?_ ?_
    · rintro _ ⟨_,_,_,_,rfl⟩
      exact rbp_run _
    refine Pass.finish ht (ht.copies size _ sp saved) ?_
    intro pair u hu
    obtain ⟨sp',bp'⟩ := pair
    refine stackGet ?_ (by rintro _ ⟨_,_,_,_,rfl⟩; rfl)
    refine stackGet ?_ (by rintro _ ⟨_,_,_,_,rfl⟩; rfl)
    refine Pass.finish hu (hu.push size _ _) ?_
    intro last b hb
    exact hb.finish size _ last alloc
  · exact ht.finish size _ sp alloc

end Kernel.Proofs.Direct.UserAccess.Enter
