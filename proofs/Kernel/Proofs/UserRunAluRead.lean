import Kernel.Proofs.UserRunAluForm
import Kernel.Proofs.UserInstrVex

namespace Kernel.Proofs.Direct.UserInstr.AluImm
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable [inst : Bindings] {z t : BusCpu} {c : Instruction_Context} {a : Addr} {err : Prefix.Error}

def Blocked (c : Instruction_Context) (a : Addr) (len : Int) (z t : BusCpu)
    (err : Prefix.Error) : Prop :=
  (Mem_Fetch a len).run z = (.error err,t) ∨
    ∃ imm, (Mem_Fetch a len).run z = (.ok imm,t) ∧ c.lock_prefix_present = true ∧ err = Prefix.ud

theorem Kind.byteBlocked (kind : Kind) (rx : c.rex2_prefix_present = false)
    (h : Blocked c a 8 z t err) :
    (kind.byteForm a c).run z = (.error err,t) := by
  cases kind <;> simp only [Kind.byteForm]
  case' add => unfold Instructions.ADD_AL_IMMb
  case' bitOr => unfold Instructions.OR_AL_IMMb
  case' adc => unfold Instructions.ADC_AL_IMMb
  case' sbb => unfold Instructions.SBB_AL_IMMb
  case' bitAnd => unfold Instructions.AND_AL_IMMb
  case' sub => unfold Instructions.SUB_AL_IMMb
  case' bitXor => unfold Instructions.XOR_AL_IMMb
  case' cmp => unfold Instructions.CMP_AL_IMMb
  case' test =>
    unfold Instructions.TEST_AL_IMMb
    rw [rx]
  all_goals
    spec_bind_with (al_run z)
    rcases h with bad | ⟨imm,rd,lock,rfl⟩
    · exact specM_bind_run_error _ _ bad
    · spec_bind_with rd
      rw [lock]
      rfl

theorem Kind.wideBlocked (kind : Kind) (rx : c.rex2_prefix_present = false)
    (size : c.operand_size = 16 ∨ c.operand_size = 32 ∨ c.operand_size = 64)
    (h : Blocked c a (Std.Integer.Min c.operand_size 32) z t err) :
    (kind.wideForm a c).run z = (.error err,t) := by
  have range : 0 < (Std.Integer.Min c.operand_size 32).toNat ∧
      ((Std.Integer.Min c.operand_size 32).toNat : Int) ≤ c.operand_size := by
    rcases size with sz | sz | sz <;> rw [sz] <;> decide
  have lo : 0 ≤ c.operand_size := by omega
  have hi : c.operand_size ≤ 64 := by omega
  cases kind <;> simp only [Kind.wideForm]
  case' add => unfold Instructions.ADD_OrAX_IMMz
  case' bitOr => unfold Instructions.OR_OrAX_IMMz
  case' adc => unfold Instructions.ADC_OrAX_IMMz
  case' sbb => unfold Instructions.SBB_OrAX_IMMz
  case' bitAnd => unfold Instructions.AND_OrAX_IMMz
  case' sub => unfold Instructions.SUB_OrAX_IMMz
  case' bitXor => unfold Instructions.XOR_OrAX_IMMz
  case' cmp => unfold Instructions.CMP_OrAX_IMMz
  case' test =>
    unfold Instructions.TEST_OrAX_IMMz
    rw [rx]
  all_goals
    simp only [assert_of_true (decide_eq_true hi),assert_of_true (decide_eq_true lo),pure_bind]
    spec_bind_with (rax_run z)
    rcases h with bad | ⟨imm,rd,lock,rfl⟩
    · exact specM_bind_run_error _ _ bad
    · spec_bind_with rd
      rw [stdSignExtend_eq_pure (n := Std.Integer.Min c.operand_size 32) imm range.1 range.2,lock]
      rfl

end Kernel.Proofs.Direct.UserInstr.AluImm
