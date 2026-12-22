import Kernel.Proofs.UserAccessPushSized

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.maxSteps 400

def pushRegs (s : BusCpu) (n : Nat) : Runtime.Array 32 Addr :=
  ((Operand.reg 4 : Operand 64).write s (stackPtr s - BitVec.ofNat 64 (n/8))).GPR

variable [inst : Bindings] {s : BusCpu} {i : Fin 16} {n : Nat}

theorem pushOp (a : AccessState inst i s) (stack : s.SS.is_stack = some true)
    (cs : s.CS.selector = 0x2b) (v : BitVec n) (size : StackSize n) :
    (∃ e bits, DataFault e ∧ ∀ z, UserInstr.Prefix.Variant i s z →
      (Instructions.Operations.PUSH n v).run z = (.error e,skipBits z bits)) ∨
    (∃ ops, Confined i ops ∧ ∀ z, UserInstr.Prefix.Variant i s z →
      (Instructions.Operations.PUSH n v).run z =
        (.ok (),{afterPush z ops with GPR := pushRegs s n})) := by
  rcases push a.hardware a.holes a.backed stack cs (stackPtr s) v size size false with
      ⟨e,bits,err,fail⟩ | ⟨ops,hc,run⟩
  · refine .inl ⟨e,bits,err,?_⟩
    intro z hz
    have bad := fail z hz
    obtain ⟨_,_,_,_,rfl⟩ := hz
    unfold Instructions.Operations.PUSH
    simp only [size.valid,assert_of_true,pure_bind]
    spec_run_until [MonadState.get => get_run _,RSP => rsp_run _]
    exact specM_bind_run_error _ _ bad
  · refine .inr ⟨ops,hc,?_⟩
    intro z hz
    have ok := run z hz
    obtain ⟨_,_,_,_,rfl⟩ := hz
    unfold Instructions.Operations.PUSH
    simp only [size.valid,assert_of_true,pure_bind]
    spec_run [MonadState.get => get_run _,RSP => rsp_run _,Push_Stack => ok,
      RSP_write => rspWrite_run _ _]

theorem popOp (a : AccessState inst i s) (stack : s.SS.is_stack = some true)
    (code : s.SS.is_code.isSome) (data : s.SS.is_64bit_mode_data_segment.isSome)
    (size : StackSize n) :
    (∃ e, DataFault e ∧ ∀ z, UserInstr.Prefix.Variant i s z →
      (Instructions.Operations.POP n).run z = (.error e,afterFetches z 1)) ∨
    (∃ v : BitVec n, ∀ z, UserInstr.Prefix.Variant i s z →
      (Instructions.Operations.POP n).run z =
        (.ok (v,stackPtr s + BitVec.ofNat 64 (n/8)),dataAccess z "load")) := by
  rcases pop a.hardware a.holes a.backed stack code data (stackPtr s) size size with
      ⟨e,err,fail⟩ | ⟨v,run⟩
  · refine .inl ⟨e,err,?_⟩
    intro z hz
    have bad := fail z hz
    obtain ⟨_,_,_,_,rfl⟩ := hz
    unfold Instructions.Operations.POP
    simp only [size.valid,assert_of_true,pure_bind]
    spec_run_until [MonadState.get => get_run _,RSP => rsp_run _]
    exact specM_bind_run_error _ _ bad
  · refine .inr ⟨v,?_⟩
    intro z hz
    have ok := run z hz
    obtain ⟨_,_,_,_,rfl⟩ := hz
    unfold Instructions.Operations.POP
    simp only [size.valid,assert_of_true,pure_bind]
    spec_run [MonadState.get => get_run _,RSP => rsp_run _,Pop_Stack => ok]

end Kernel.Proofs.Direct.UserAccess
