import Kernel.Proofs.PrepNmiUserInstrStack
import Kernel.Proofs.UserInstrCanonical
import Kernel.Proofs.UserAccessChain
import Kernel.Proofs.UserAccessPush
import Kernel.Proofs.UserAccessPop

namespace Kernel.Proofs.Direct.UserInstr.Branch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
open UserAccess
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.maxSteps 500

variable {i : Fin 16} {s z : BusCpu}

theorem stackView (v : Prefix.Variant i s z) :
    z.SS = s.SS ∧ stackPtr z = stackPtr s ∧ z.CS = s.CS ∧ z.Next_IP = s.Next_IP := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem skipZero (z : BusCpu) : skipBits z 0 = z := by
  unfold skipBits
  rw [oracleSkip_zero]

variable [inst : Bindings]

theorem checkVariant (a : AccessState inst i s) (v : Prefix.Variant i s z) (dest : Addr) :
    (Check_New_RIP z.CS dest).run z =
      (if canonical48 dest then .ok () else .error gp,z) := by
  have hw := variantHardware a.hardware v
  exact check_target hw.machine hw.flat dest

theorem callVariants (a : AccessState inst i s) (stack : s.SS.is_stack = some true)
    (cs : s.CS.selector = 0x2b) (dest : Addr) :
    (∃ e bits, DataFault e ∧ ∀ z, Prefix.Variant i s z →
      Called z dest (.error e) (skipBits z bits)) ∨
    (Canonical dest ∧ ∃ ops, Confined i ops ∧ ∀ z, Prefix.Variant i s z →
      Called z dest (.ok ()) (moved (afterPush z ops) dest (stackPtr s - 8))) := by
  cases ok : canonical48 dest with
  | false =>
    refine .inl ⟨gp,0,gpFault,?_⟩
    intro z v
    rw [skipZero]
    apply Called.bad
    rw [checkVariant a v,ok]
    rfl
  | true =>
    have check (z) (v : Prefix.Variant i s z) :
        (Check_New_RIP z.CS dest).run z = (.ok (),z) := by
      rw [checkVariant a v,ok]
      rfl
    rcases push64 a.hardware a.holes a.backed stack cs (stackPtr s) s.Next_IP with
      ⟨e,bits,err,push⟩ | ⟨ops,conf,push⟩
    · refine .inl ⟨e,bits,err,?_⟩
      intro z v
      apply Called.fault (check z v)
      obtain ⟨ss,sp,code,ip⟩ := stackView v
      rw [ss,sp,code,ip]
      exact push z v
    · refine .inr ⟨by unfold Canonical; rw [position,ok],ops,conf,?_⟩
      intro z v
      refine Called.done (check z v) ?_ rfl rfl
      obtain ⟨ss,sp,code,ip⟩ := stackView v
      rw [ss,sp,code,ip]
      exact push z v

theorem retVariants (a : AccessState inst i s) (stack : s.SS.is_stack = some true)
    (code : s.SS.is_code.isSome) (data : s.SS.is_64bit_mode_data_segment.isSome)
    (imm : BitVec 16) :
    (∃ e, DataFault e ∧ ∀ z, Prefix.Variant i s z →
      Returned z imm (.error e) (afterFetches z 1)) ∨
    (∀ z, Prefix.Variant i s z → Returned z imm (.error gp) (dataAccess z "load")) ∨
    (∃ dest, Canonical dest ∧ ∀ z, Prefix.Variant i s z →
      Returned z imm (.ok ()) (moved (dataAccess z "load") dest
        (stackPtr s + 8 + imm.setWidth 64))) := by
  rcases pop64 a.hardware a.holes a.backed stack code data (stackPtr s) with
    ⟨e,err,pop⟩ | ⟨dest,pop⟩
  · refine .inl ⟨e,err,?_⟩
    intro z v
    apply Returned.failed
    obtain ⟨ss,sp,_⟩ := stackView v
    rw [ss,sp]
    exact pop z v
  have read (z) (v : Prefix.Variant i s z) :
      (Pop_Stack z.SS (stackPtr z) 64 64).run z =
        (.ok (dest,stackPtr s + 8#64),dataAccess z "load") := by
    obtain ⟨ss,sp,_⟩ := stackView v
    rw [ss,sp]
    exact pop z v
  cases ok : canonical48 dest
  · refine .inr (.inl ?_)
    intro z v
    refine Returned.checked (r := .error gp) (read z v) rfl rfl ?_
    rw [checkVariant a.load (variantLoad v),ok]
    rfl
  · refine .inr (.inr ⟨dest,by unfold Canonical; rw [position,ok],?_⟩)
    intro z v
    refine Returned.checked (r := .ok ()) (read z v) rfl rfl ?_
    rw [checkVariant a.load (variantLoad v),ok]
    rfl

end Kernel.Proofs.Direct.UserInstr.Branch
