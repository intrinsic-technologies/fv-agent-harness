import Kernel.Proofs.UserInstrOpcode
import X86Proofs.Instructions.Call.Form

namespace Kernel.Proofs.Direct.UserInstr.Branch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.maxSteps 500

def jumped (t : BusCpu) (dest : Addr) : BusCpu :=
  {t with RIP := dest, Branch_Taken := true}

def moved (t : BusCpu) (dest sp : Addr) : BusCpu :=
  (Operand.reg 4 : Operand 64).write (jumped t dest) sp

variable [inst : Bindings] {t u : BusCpu} {r : Result Unit} {dest : Addr}

inductive Returned (t : BusCpu) (imm : BitVec 16) : Result Unit → BusCpu → Prop
  | failed {e : Prefix.Error} {v : BusCpu}
      (read : (Pop_Stack t.SS (stackPtr t) 64 64).run t = (.error e,v)) :
      Returned t imm (.error e) v
  | checked {dest sp : Addr} {v : BusCpu} {r : Result Unit}
      (read : (Pop_Stack t.SS (stackPtr t) 64 64).run t = (.ok (dest,sp),v))
      (ctrl : v.CR4 = t.CR4) (cpl : v.CPL = t.CPL)
      (check : (Check_New_RIP v.CS dest).run v = (r,v)) :
      Returned t imm r (match r with
        | .error _ => v
        | .ok () => moved v dest (sp + imm.setWidth 64))

theorem Returned.run {imm : BitVec 16} (h : Returned t imm r u)
    (m : Walk.Machine inst t) (usr : t.CPL = 3) :
    (X86.Instructions.Operations.RET_NEAR 64 64 imm).run t = (r,u) := by
  have hz (v : BusCpu) : (Std.Bits.Zero_Extend (source_size := 16) imm 64 :
      Runtime.SpecM X86.Exception BusCpu Addr).run v = (.ok (imm.setWidth 64),v) := by
    simp [x86_runtime,pure,ExceptT.pure,ExceptT.run,ExceptT.mk,StateT.pure]
  unfold X86.Instructions.Operations.RET_NEAR
  simp only [bitSlice_get_bits_self,assignSlice_bits_self]
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (get_run t)
  spec_bind_with (rsp_run t)
  cases h with
  | failed read => exact specM_bind_run_error _ _ read
  | @checked a sp v res read ctrl cpl check =>
    have bounds : 0 ≤ v.CPL ∧ v.CPL ≤ 3 := by rw [cpl,usr]; decide
    have cet : Prelude.CR4.ControlFlowEnforcementDisabled v.CR4 := by
      rw [ctrl,m.cr4]; exact ⟨rfl⟩
    spec_bind_with read
    spec_bind_with (get_run v)
    spec_bind_with (isShadowStackEnabled_run_of_cet v bounds cet)
    simp only [Bool.false_eq_true,↓reduceIte]
    spec_bind_with (get_run v)
    cases r with
    | error e => exact specM_bind_run_error _ _ check
    | ok val =>
      cases val
      spec_bind_with check
      spec_bind_with (branchNear_run v a)
      spec_bind_with (hz _)
      spec_bind_with (rsp_run _)
      exact (rspWrite_run _ _).trans rfl

inductive Called (t : BusCpu) (dest : Addr) : Result Unit → BusCpu → Prop
  | bad {e : Prefix.Error} (fail : (Check_New_RIP t.CS dest).run t = (.error e,t)) :
      Called t dest (.error e) t
  | fault {e : Prefix.Error} {v : BusCpu} (check : (Check_New_RIP t.CS dest).run t = (.ok (),t))
      (push : (Push_Stack t.SS (stackPtr t) t.CS 64 64 t.Next_IP false).run t = (.error e,v)) :
      Called t dest (.error e) v
  | done {sp : Addr} {v : BusCpu} (check : (Check_New_RIP t.CS dest).run t = (.ok (),t))
      (push : (Push_Stack t.SS (stackPtr t) t.CS 64 64 t.Next_IP false).run t = (.ok sp,v))
      (ctrl : v.CR4 = t.CR4) (cpl : v.CPL = t.CPL) :
      Called t dest (.ok ()) (moved v dest sp)

set_option hygiene false in
local macro "finish_call " addr:term : tactic => `(tactic| (
  have bounds : 0 ≤ t.CPL ∧ t.CPL ≤ 3 := by rw [usr]; decide
  have cet : Prelude.CR4.ControlFlowEnforcementDisabled t.CR4 := by
    rw [m.cr4]; exact ⟨rfl⟩
  spec_bind_with (isShadowStackEnabled_run_of_cet t bounds cet)
  spec_bind_rfl
  simp only [HAnd.hAnd,AndOp.and,strictAnd,Bool.false_and,Bool.not_false,↓reduceIte]
  spec_bind_with (get_run t)
  cases h
  case bad fail => exact specM_bind_run_error _ _ fail
  case' fault check push =>
    spec_bind_with check
    spec_bind_with (get_run t)
    spec_bind_with (rsp_run t)
    spec_bind_with (get_run t)
    spec_bind_with (get_run t)
    exact specM_bind_run_error _ _ push
  case done sp v check push ctrl cpl =>
    spec_bind_with check
    spec_bind_with (get_run t)
    spec_bind_with (rsp_run t)
    spec_bind_with (get_run t)
    spec_bind_with (get_run t)
    spec_bind_with push
    simp only [Bool.false_eq_true,↓reduceIte]
    spec_bind_with (rspWrite_run v sp)
    spec_bind_with (branchNear_run _ _)
    spec_bind_with (get_run _)
    have lim : 0 ≤ v.CPL ∧ v.CPL ≤ 3 := by rw [cpl]; exact bounds
    have stop : Prelude.CR4.ControlFlowEnforcementDisabled v.CR4 := by rw [ctrl]; exact cet
    spec_bind_with (isEndBranchEnabledAndNotSuppressed_run_of_cet
      ({ (Operand.reg 4 : Operand 64).write v sp with RIP := $addr, Branch_Taken := true } : BusCpu)
      lim stop)
    rfl))

theorem Called.relative {off : Addr} (h : Called t (BitVec.add t.Next_IP off) r u)
    (m : Walk.Machine inst t) (usr : t.CPL = 3) (mode : In64BitMode t) (c : Instruction_Context) :
    (X86.Instructions.Operations.CALL_NEAR 64 c off true false false).run t = (r,u) := by
  unfold X86.Instructions.Operations.CALL_NEAR
  simp only [bitSlice_get_bits_self]
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (signExtend64_run off t)
  spec_bind_with (relativeBranchWrap_run t _ _ mode)
  repeat spec_bind_rfl
  finish_call (BitVec.add t.Next_IP off)

theorem Called.indirect (h : Called t dest r u) (m : Walk.Machine inst t) (usr : t.CPL = 3)
    (c : Instruction_Context) (noTrack : Bool) :
    (X86.Instructions.Operations.CALL_NEAR 64 c dest false true noTrack).run t = (r,u) := by
  unfold X86.Instructions.Operations.CALL_NEAR
  simp only [bitSlice_get_bits_self]
  spec_bind_rfl
  simp only [Bool.false_eq_true,↓reduceIte]
  spec_bind_with (zeroExtend_full_run t dest)
  spec_bind_with (get_run t)
  finish_call dest

theorem indirectJump (m : Walk.Machine inst t) (usr : t.CPL = 3)
    (check : (Check_New_RIP t.CS dest).run t = (r,t)) (c : Instruction_Context) (noTrack : Bool) :
    (X86.Instructions.Operations.JMP_NEAR 64 c dest true noTrack).run t =
      (r,match r with | .error _ => t | .ok () => jumped t dest) := by
  have bounds : 0 ≤ t.CPL ∧ t.CPL ≤ 3 := by rw [usr]; decide
  have cet : Prelude.CR4.ControlFlowEnforcementDisabled t.CR4 := by rw [m.cr4]; exact ⟨rfl⟩
  unfold X86.Instructions.Operations.JMP_NEAR
  spec_bind_rfl
  simp only [↓reduceIte]
  spec_bind_with (zeroExtend_full_run t dest)
  spec_bind_with (get_run t)
  cases r with
  | error e => exact specM_bind_run_error _ _ check
  | ok val =>
    cases val
    spec_bind_with check
    spec_bind_with (branchNear_run t dest)
    spec_bind_with (get_run _)
    spec_bind_with (isEndBranchEnabledAndNotSuppressed_run_of_cet (jumped t dest) bounds cet)
    rfl

end Kernel.Proofs.Direct.UserInstr.Branch
