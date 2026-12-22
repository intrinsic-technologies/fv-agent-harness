import X86Proofs.Instructions.Add.Generated.AccImm8.Form
import X86Proofs.Instructions.Add.Generated.AccImm32.Form
import X86Proofs.Instructions.Or.Generated.AccImm8.Form
import X86Proofs.Instructions.Or.Generated.AccImm32.Form
import X86Proofs.Instructions.Adc.Generated.AccImm8.Form
import X86Proofs.Instructions.Adc.Generated.AccImm32.Form
import X86Proofs.Instructions.Sbb.Generated.AccImm8.Form
import X86Proofs.Instructions.Sbb.Generated.AccImm32.Form
import X86Proofs.Instructions.And.Generated.AccImm8.Form
import X86Proofs.Instructions.And.Generated.AccImm32.Form
import X86Proofs.Instructions.Sub.Generated.AccImm8.Form
import X86Proofs.Instructions.Sub.Generated.AccImm32.Form
import X86Proofs.Instructions.Xor.Generated.AccImm8.Form
import X86Proofs.Instructions.Xor.Generated.AccImm32.Form
import X86Proofs.Instructions.Cmp.Generated.AccImm8.Form
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Form
import X86Proofs.Instructions.Test.Generated.AccImm8.Form
import X86Proofs.Instructions.Test.Generated.AccImm32.Form
import Kernel.Proofs.UserInstrBytes

namespace Kernel.Proofs.Direct.UserInstr.AluImm
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

inductive Kind where
  | add
  | bitOr
  | adc
  | sbb
  | bitAnd
  | sub
  | bitXor
  | cmp
  | test

inductive Result (w : Nat) where
  | write (out : BitVec w × StatusFlags) (bits : Nat)
  | flags (out : StatusFlags) (bits : Nat)

def Result.commit {w : Nat} (v : Result w) (t : BusCpu) (next : Addr) : BusCpu :=
  match v with
  | .write out bits => writeOutputs t (.reg 0) out bits next
  | .flags out bits => writeFlagsOutputs t out bits next

def Kind.eval {w : Nat} (kind : Kind) (x y : BitVec w) (cf af : Bool) : Result w :=
  match kind with
  | .add => .write (addSpec x y) 0
  | .bitOr => .write (orSpec af x y) 1
  | .adc => .write (adcSpec cf x y) 0
  | .sbb => .write (sbbSpec cf x y) 0
  | .bitAnd => .write (andSpec af x y) 1
  | .sub => .write (subSpec x y) 0
  | .bitXor => .write (xorSpec af x y) 1
  | .cmp => .flags (cmpSpec x y) 0
  | .test => .flags (testSpec af x y) 1

def Kind.result {len : Nat} (kind : Kind) (w : Nat) (imm : BitVec len) (z t : BusCpu) : Result w :=
  kind.eval ((Operand.reg 0 : Operand w).read z) (imm.signExtend w)
    (StatusFlags.ofRFLAGS t.RFLAGS).CF (oracleBit t.oracle)

variable [inst : Bindings] {z t : BusCpu} {c : Instruction_Context} {a : Addr}

def Kind.byteForm (kind : Kind) (a : Addr) (c : Instruction_Context) : Prefix.SM Unit :=
  match kind with
  | .add => Instructions.ADD_AL_IMMb a c
  | .bitOr => Instructions.OR_AL_IMMb a c
  | .adc => Instructions.ADC_AL_IMMb a c
  | .sbb => Instructions.SBB_AL_IMMb a c
  | .bitAnd => Instructions.AND_AL_IMMb a c
  | .sub => Instructions.SUB_AL_IMMb a c
  | .bitXor => Instructions.XOR_AL_IMMb a c
  | .cmp => Instructions.CMP_AL_IMMb a c
  | .test => Instructions.TEST_AL_IMMb a c

def Kind.wideForm (kind : Kind) (a : Addr) (c : Instruction_Context) : Prefix.SM Unit :=
  match kind with
  | .add => Instructions.ADD_OrAX_IMMz a c
  | .bitOr => Instructions.OR_OrAX_IMMz a c
  | .adc => Instructions.ADC_OrAX_IMMz a c
  | .sbb => Instructions.SBB_OrAX_IMMz a c
  | .bitAnd => Instructions.AND_OrAX_IMMz a c
  | .sub => Instructions.SUB_OrAX_IMMz a c
  | .bitXor => Instructions.XOR_OrAX_IMMz a c
  | .cmp => Instructions.CMP_OrAX_IMMz a c
  | .test => Instructions.TEST_OrAX_IMMz a c

theorem Kind.byteOK (kind : Kind) (rx : c.rex2_prefix_present = false)
    (free : c.lock_prefix_present = false) {imm : BitVec 8}
    (rd : (Mem_Fetch a 8).run z = (.ok imm,t)) :
    (kind.byteForm a c).run z =
      (.ok (),(kind.result 8 imm z t).commit t (BitVec.add a 1#64)) := by
  cases kind
  · exact add_al_imm8_form z t a c imm free rd
  · exact or_al_imm8_form z t a c imm free rd
  · exact adc_al_imm8_form z t a c imm free rd
  · exact sbb_al_imm8_form z t a c imm free rd
  · exact and_al_imm8_form z t a c imm free rd
  · exact sub_al_imm8_form z t a c imm free rd
  · exact xor_al_imm8_form z t a c imm free rd
  · exact cmp_al_imm8_form z t a c imm free rd
  · exact test_al_imm8_form z t a c imm rx free rd

theorem Kind.wordOK (kind : Kind) (rx : c.rex2_prefix_present = false)
    (size : c.operand_size = 16) (free : c.lock_prefix_present = false) {imm : BitVec 16}
    (rd : (Mem_Fetch a 16).run z = (.ok imm,t)) :
    (kind.wideForm a c).run z =
      (.ok (),(kind.result 16 imm z t).commit t (BitVec.add a 2#64)) := by
  cases kind
  · exact add_ax_imm16_form z t a c imm size free rd
  · exact or_ax_imm16_form z t a c imm size free rd
  · exact adc_ax_imm16_form z t a c imm size free rd
  · exact sbb_ax_imm16_form z t a c imm size free rd
  · exact and_ax_imm16_form z t a c imm size free rd
  · exact sub_ax_imm16_form z t a c imm size free rd
  · exact xor_ax_imm16_form z t a c imm size free rd
  · exact cmp_ax_imm16_form z t a c imm size free rd
  · exact test_ax_imm16_form z t a c imm size rx free rd

theorem Kind.wideOK (kind : Kind) (rx : c.rex2_prefix_present = false)
    {w : Nat} (width : w = 64 ∨ w = 32) (size : c.operand_size = w)
    (free : c.lock_prefix_present = false) {imm : BitVec 32}
    (rd : (Mem_Fetch a 32).run z = (.ok imm,t)) :
    (kind.wideForm a c).run z =
      (.ok (),(kind.result w imm z t).commit t (BitVec.add a 4#64)) := by
  cases kind
  · exact add_rax_imm32_form z t a c imm w width size free rd
  · exact or_rax_imm32_form z t a c imm w width size free rd
  · exact adc_rax_imm32_form z t a c imm w width size free rd
  · exact sbb_rax_imm32_form z t a c imm w width size free rd
  · exact and_rax_imm32_form z t a c imm w width size free rd
  · exact sub_rax_imm32_form z t a c imm w width size free rd
  · exact xor_rax_imm32_form z t a c imm w width size free rd
  · exact cmp_rax_imm32_form z t a c imm w width size free rd
  · exact test_rax_imm32_form z t a c imm w width size rx free rd

end Kernel.Proofs.Direct.UserInstr.AluImm
