import Kernel.Proofs.PrepTablesUserInstrStore
import Kernel.Proofs.PrepTablesUserInstrDt
import Kernel.Proofs.PrepTablesUserInstrInvlpg
import Kernel.Proofs.PrepTablesUserInstrDenyForms
import Kernel.Proofs.UserInstrModRM

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

namespace Seven

def picked (b : BitVec 8) : Bool :=
  (b.extractLsb' 6 2 == 3#2 && (b.extractLsb' 3 3 == 6#3 || b.extractLsb' 3 3 == 4#3 ||
    (b.extractLsb' 3 3 == 7#3 && b.extractLsb' 0 3 == 0#3))) ||
  (!(b.extractLsb' 6 2 == 3#2) && !(b.extractLsb' 3 3 == 5#3))

def zeroForm (e : Except (Runtime.Error Empty) Int) : Bool :=
  match e with
  | .ok q => q == 0
  | .error _ => false

theorem zeroForm_all : ∀ v : Fin 256, picked (BitVec.ofFin v) = false →
    zeroForm (Select_Legacy_1_Opcode_01 (default : Instruction_Context) true (BitVec.ofFin v)) = true := by
  decide +kernel

theorem select_context (c : Instruction_Context) (b : BitVec 8) :
    Select_Legacy_1_Opcode_01 c true b = Select_Legacy_1_Opcode_01 (default : Instruction_Context) true b :=
  rfl

theorem select_zero (c : Instruction_Context) (b : BitVec 8) (hp : picked b = false) :
    Select_Legacy_1_Opcode_01 c true b = .ok 0 := by
  have h : zeroForm (Select_Legacy_1_Opcode_01 c true b) = true := by
    rw [select_context]
    exact zeroForm_all b.toFin hp
  cases hs : Select_Legacy_1_Opcode_01 c true b with
  | error e =>
    rw [hs] at h
    exact absurd h Bool.false_ne_true
  | ok q =>
    rw [hs] at h
    exact congrArg Except.ok (beq_iff_eq.mp h)

theorem beqFalse {w : Nat} {a b : BitVec w} (h : ¬ a = b) : (a == b) = false := by
  cases e : (a == b)
  · rfl
  · exact absurd (beq_iff_eq.mp e) h

theorem reg5 (b : BitVec 8) (h0 : ¬ b.extractLsb' 3 3 = 0#3) (h1 : ¬ b.extractLsb' 3 3 = 1#3)
    (h2 : ¬ b.extractLsb' 3 3 = 2#3) (h3 : ¬ b.extractLsb' 3 3 = 3#3) (h4 : ¬ b.extractLsb' 3 3 = 4#3)
    (h6 : ¬ b.extractLsb' 3 3 = 6#3) (h7 : ¬ b.extractLsb' 3 3 = 7#3) : b.extractLsb' 3 3 = 5#3 := by
  bv_omega

variable [inst : Bindings]

def after (ip : Addr) (context : Instruction_Context) (modrm : BitVec 8) (decoder_form_index : Int) :
    Prefix.SM Unit := do
  let mod : X86.Runtime.Bits 2 := modrm[7:6]
  let rm : X86.Runtime.Bits 3 := modrm[2:0]
  if (decoder_form_index == 1) then
    X86.Instructions.LMSW_GPR16 (← X86.Helpers.Std.Bits.Add_int (n := 64) ip 2) context rm
    return ()
  if (decoder_form_index == 2) then
    X86.Instructions.LMSW_MEMw (← X86.Helpers.Std.Bits.Add_int (n := 64) ip 2) context mod rm
    return ()
  if (decoder_form_index == 3) then
    X86.Instructions.LGDT_MEMs64 (← X86.Helpers.Std.Bits.Add_int (n := 64) ip 2) context mod rm
    return ()
  if (decoder_form_index == 4) then
    X86.Instructions.LIDT_MEMs64 (← X86.Helpers.Std.Bits.Add_int (n := 64) ip 2) context mod rm
    return ()
  if (decoder_form_index == 5) then
    X86.Instructions.SGDT_MEMs64 (← X86.Helpers.Std.Bits.Add_int (n := 64) ip 2) context mod rm
    return ()
  if (decoder_form_index == 6) then
    X86.Instructions.SIDT_MEMs64 (← X86.Helpers.Std.Bits.Add_int (n := 64) ip 2) context mod rm
    return ()
  if (decoder_form_index == 7) then
    X86.Instructions.SWAPGS (← X86.Helpers.Std.Bits.Add_int (n := 64) ip 2) context
    return ()
  if (decoder_form_index == 8) then
    X86.Instructions.SMSW_GPRv (← X86.Helpers.Std.Bits.Add_int (n := 64) ip 2) context rm
    return ()
  if (decoder_form_index == 9) then
    X86.Instructions.SMSW_MEMw (← X86.Helpers.Std.Bits.Add_int (n := 64) ip 2) context mod rm
    return ()
  if (decoder_form_index == 10) then
    X86.Instructions.INVLPG_MEMb (← X86.Helpers.Std.Bits.Add_int (n := 64) ip 2) context mod rm
    return ()
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b000 and modrm[2:0] == 0b000 and ((← In_64Bit_Mode) and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b000 and modrm[2:0] == 0b001 and ((← In_64Bit_Mode) and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b000 and modrm[2:0] == 0b010 and ((← In_64Bit_Mode) and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b000 and modrm[2:0] == 0b011 and ((← In_64Bit_Mode) and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b000 and modrm[2:0] == 0b100 and ((← In_64Bit_Mode) and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b000 and modrm[2:0] == 0b101 and ((← In_64Bit_Mode) and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b000 and modrm[2:0] == 0b110 and ((← In_64Bit_Mode) and context.osz_prefix_present and context.rep_prefix == 0)) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b000 and modrm[2:0] == 0b111 and ((← In_64Bit_Mode) and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b001 and modrm[2:0] == 0b000 and ((← In_64Bit_Mode) and (not context.osz_prefix_present and (context.rep_prefix == 0 and context.address_size == 16 or (context.rep_prefix == 242 or context.rep_prefix == 243) and context.lock_prefix_present) or context.osz_prefix_present and context.lock_prefix_present))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b001 and modrm[2:0] == 0b001 and ((← In_64Bit_Mode) and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) and context.lock_prefix_present or context.osz_prefix_present and context.lock_prefix_present))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b001 and modrm[2:0] == 0b010 and ((← In_64Bit_Mode) and context.osz_prefix_present and context.rep_prefix == 0)) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b001 and modrm[2:0] == 0b011 and ((← In_64Bit_Mode) and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b001 and modrm[2:0] == 0b100 and ((← In_64Bit_Mode) and (not context.osz_prefix_present or context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243)))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b001 and modrm[2:0] == 0b101 and ((← In_64Bit_Mode) and (not context.osz_prefix_present or context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243)))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b001 and modrm[2:0] == 0b110 and ((← In_64Bit_Mode) and (not context.osz_prefix_present or context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243)))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b001 and modrm[2:0] == 0b111 and ((← In_64Bit_Mode) and (context.rep_prefix == 242 or context.rep_prefix == 243))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b010 and modrm[2:0] == 0b000 and ((← In_64Bit_Mode) and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b010 and modrm[2:0] == 0b001 and ((← In_64Bit_Mode) and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b010 and modrm[2:0] == 0b010 and (← In_64Bit_Mode)) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b010 and modrm[2:0] == 0b011 and (← In_64Bit_Mode)) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b010 and modrm[2:0] == 0b100 and ((← In_64Bit_Mode) and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b010 and modrm[2:0] == 0b101 and ((← In_64Bit_Mode) and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b010 and modrm[2:0] == 0b110 and ((← In_64Bit_Mode) and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b010 and modrm[2:0] == 0b111 and ((← In_64Bit_Mode) and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b101 and modrm[2:0] == 0b000 and ((← In_64Bit_Mode) and context.osz_prefix_present and context.rep_prefix == 0)) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b101 and modrm[2:0] == 0b001 and ((← In_64Bit_Mode) and (context.rep_prefix == 0 or context.rep_prefix == 243))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b101 and modrm[2:0] == 0b010 and ((← In_64Bit_Mode) and (context.rep_prefix == 0 or context.rep_prefix == 242))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b101 and modrm[2:0] == 0b011 and (← In_64Bit_Mode)) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b101 and modrm[2:0] == 0b100 and ((← In_64Bit_Mode) and (context.rep_prefix == 0 or context.rep_prefix == 242))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b101 and modrm[2:0] == 0b101 and ((← In_64Bit_Mode) and (context.rep_prefix == 0 or context.rep_prefix == 242))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b101 and modrm[2:0] == 0b110 and ((← In_64Bit_Mode) and (not context.osz_prefix_present and context.rep_prefix == 242 or context.osz_prefix_present and (context.rep_prefix == 0 or context.rep_prefix == 242)))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b101 and modrm[2:0] == 0b111 and ((← In_64Bit_Mode) and (not context.osz_prefix_present and context.rep_prefix == 242 or context.osz_prefix_present and (context.rep_prefix == 0 or context.rep_prefix == 242)))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b111 and modrm[2:0] == 0b010 and ((← In_64Bit_Mode) and (not context.osz_prefix_present and (context.rep_prefix == 0 and context.address_size == 16 or context.rep_prefix == 242) or context.osz_prefix_present and (context.rep_prefix == 0 or context.rep_prefix == 242)))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b111 and modrm[2:0] == 0b011 and ((← In_64Bit_Mode) and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b111 and modrm[2:0] == 0b110 and ((← In_64Bit_Mode) and (not context.osz_prefix_present and context.rep_prefix == 0 and context.address_size == 16 or context.osz_prefix_present and context.rep_prefix == 0))) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] == 0b11 and modrm[5:3] == 0b111 and modrm[2:0] == 0b111 and ((← In_64Bit_Mode) and context.osz_prefix_present and context.rep_prefix == 0)) then
    liftM (Report_Invalid_Opcode)
  if (modrm[7:6] != 0b11 and modrm[5:3] == 0b101 and ((← In_64Bit_Mode) and (context.rep_prefix == 0 or context.rep_prefix == 242))) then
    liftM (Report_Invalid_Opcode)
  Fault_Legacy_1_Opcode_01_CPUID_1 ip context modrm
  Fault_Legacy_1_Opcode_01_CPUID_2 ip context modrm
  Fault_Legacy_1_Opcode_01_CPUID_3 ip context modrm
  Fault_Legacy_1_Opcode_01_CPUID_4 ip context modrm
  Fault_Legacy_1_Opcode_01_CPUID_5 ip context modrm
  Fault_Legacy_1_Opcode_01_CPUID_6 ip context modrm
  Unimplemented_Feature "unselected instruction form" false true

abbrev unselected (ip : Addr) (context : Instruction_Context) (modrm : BitVec 8) :
    Prefix.SM Unit := do
  Fault_Legacy_1_Opcode_01_CPUID_1 ip context modrm
  Fault_Legacy_1_Opcode_01_CPUID_2 ip context modrm
  Fault_Legacy_1_Opcode_01_CPUID_3 ip context modrm
  Fault_Legacy_1_Opcode_01_CPUID_4 ip context modrm
  Fault_Legacy_1_Opcode_01_CPUID_5 ip context modrm
  Fault_Legacy_1_Opcode_01_CPUID_6 ip context modrm
  Unimplemented_Feature "unselected instruction form" false true

def guards : List (Bool → Bool) → Prefix.SM Unit → Prefix.SM Unit
  | [], k => k
  | g :: gs, k => do
    if g (← In_64Bit_Mode) then
      liftM (Report_Invalid_Opcode)
    guards gs k

def conds (context : Instruction_Context) (modrm : BitVec 8) : List (Bool → Bool) :=
  [
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b000 and modrm[2:0] == 0b000 and (mode64 and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b000 and modrm[2:0] == 0b001 and (mode64 and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b000 and modrm[2:0] == 0b010 and (mode64 and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b000 and modrm[2:0] == 0b011 and (mode64 and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b000 and modrm[2:0] == 0b100 and (mode64 and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b000 and modrm[2:0] == 0b101 and (mode64 and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b000 and modrm[2:0] == 0b110 and (mode64 and context.osz_prefix_present and context.rep_prefix == 0)),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b000 and modrm[2:0] == 0b111 and (mode64 and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b001 and modrm[2:0] == 0b000 and (mode64 and (not context.osz_prefix_present and (context.rep_prefix == 0 and context.address_size == 16 or (context.rep_prefix == 242 or context.rep_prefix == 243) and context.lock_prefix_present) or context.osz_prefix_present and context.lock_prefix_present))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b001 and modrm[2:0] == 0b001 and (mode64 and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) and context.lock_prefix_present or context.osz_prefix_present and context.lock_prefix_present))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b001 and modrm[2:0] == 0b010 and (mode64 and context.osz_prefix_present and context.rep_prefix == 0)),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b001 and modrm[2:0] == 0b011 and (mode64 and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b001 and modrm[2:0] == 0b100 and (mode64 and (not context.osz_prefix_present or context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243)))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b001 and modrm[2:0] == 0b101 and (mode64 and (not context.osz_prefix_present or context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243)))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b001 and modrm[2:0] == 0b110 and (mode64 and (not context.osz_prefix_present or context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243)))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b001 and modrm[2:0] == 0b111 and (mode64 and (context.rep_prefix == 242 or context.rep_prefix == 243))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b010 and modrm[2:0] == 0b000 and (mode64 and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b010 and modrm[2:0] == 0b001 and (mode64 and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b010 and modrm[2:0] == 0b010 and mode64),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b010 and modrm[2:0] == 0b011 and mode64),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b010 and modrm[2:0] == 0b100 and (mode64 and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b010 and modrm[2:0] == 0b101 and (mode64 and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b010 and modrm[2:0] == 0b110 and (mode64 and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b010 and modrm[2:0] == 0b111 and (mode64 and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b101 and modrm[2:0] == 0b000 and (mode64 and context.osz_prefix_present and context.rep_prefix == 0)),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b101 and modrm[2:0] == 0b001 and (mode64 and (context.rep_prefix == 0 or context.rep_prefix == 243))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b101 and modrm[2:0] == 0b010 and (mode64 and (context.rep_prefix == 0 or context.rep_prefix == 242))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b101 and modrm[2:0] == 0b011 and mode64),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b101 and modrm[2:0] == 0b100 and (mode64 and (context.rep_prefix == 0 or context.rep_prefix == 242))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b101 and modrm[2:0] == 0b101 and (mode64 and (context.rep_prefix == 0 or context.rep_prefix == 242))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b101 and modrm[2:0] == 0b110 and (mode64 and (not context.osz_prefix_present and context.rep_prefix == 242 or context.osz_prefix_present and (context.rep_prefix == 0 or context.rep_prefix == 242)))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b101 and modrm[2:0] == 0b111 and (mode64 and (not context.osz_prefix_present and context.rep_prefix == 242 or context.osz_prefix_present and (context.rep_prefix == 0 or context.rep_prefix == 242)))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b111 and modrm[2:0] == 0b010 and (mode64 and (not context.osz_prefix_present and (context.rep_prefix == 0 and context.address_size == 16 or context.rep_prefix == 242) or context.osz_prefix_present and (context.rep_prefix == 0 or context.rep_prefix == 242)))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b111 and modrm[2:0] == 0b011 and (mode64 and (not context.osz_prefix_present and (context.rep_prefix == 242 or context.rep_prefix == 243) or context.osz_prefix_present))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b111 and modrm[2:0] == 0b110 and (mode64 and (not context.osz_prefix_present and context.rep_prefix == 0 and context.address_size == 16 or context.osz_prefix_present and context.rep_prefix == 0))),
    fun mode64 => (modrm[7:6] == 0b11 and modrm[5:3] == 0b111 and modrm[2:0] == 0b111 and (mode64 and context.osz_prefix_present and context.rep_prefix == 0)),
    fun mode64 => (modrm[7:6] != 0b11 and modrm[5:3] == 0b101 and (mode64 and (context.rep_prefix == 0 or context.rep_prefix == 242)))]

theorem after_zero (ip : Addr) (c : Instruction_Context) (b : BitVec 8) :
    after ip c b 0 = guards (conds c b) (unselected ip c b) :=
  rfl

omit inst in
theorem guards_run (gs : List (Bool → Bool)) (k : Prefix.SM Unit) (t : BusCpu) (m : In64BitMode t) :
    (guards gs k).run t = if gs.any (fun g => g true) then (.error Prefix.ud,t) else k.run t := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have step : (guards (g :: gs) k).run t =
        (if g true then (liftM Report_Invalid_Opcode : Prefix.SM Unit) else guards gs k).run t := by
      rw [guards]
      spec_bind_with m
      cases g true <;> rfl
    rw [step,List.any_cons]
    cases g true
    · exact ih
    · rfl

theorem reservedRun (ip : Addr) (c : Instruction_Context) (s t : BusCpu) (b : BitVec 8)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t)) (m : In64BitMode t)
    (sel : Select_Legacy_1_Opcode_01 c true b = .ok 0) :
    (Decode_Legacy_1_Opcode_01 ip c).run s = (after ip c b 0).run t := by
  unfold Decode_Legacy_1_Opcode_01
  spec_bind_rfl
  spec_bind_with read
  spec_bind_with m
  rw [sel]
  spec_bind_rfl
  rfl

variable {i : Fin 16} {s : BusCpu} {c : Instruction_Context} {ip : Addr} {n j k : Nat}
  {keep : Bool} {m : BitVec 8}

theorem unselectedStops (env : Walk.PlatformControls inst) (mode : Prefix.Mode s)
    (mem : Prefix.Bytes i s) (ip : Addr) (c : Instruction_Context) (b : BitVec 8) :
    Prefix.Stops i s k "unimplemented feature: unselected instruction form"
      (unselected ip c b) := by
  have osxsave (j : Nat) : Prefix.ReadsUd i s j (CR4.OSXSAVE : Prefix.SM Runtime.Bit) := by
    unfold CR4.OSXSAVE
    reads_ud
  have pke (j : Nat) : Prefix.ReadsUd i s j (CR4.PKE : Prefix.SM Runtime.Bit) := by
    unfold CR4.PKE
    reads_ud
  have f1 (j : Nat) : Prefix.ReadsUd i s j (Fault_Legacy_1_Opcode_01_CPUID_1 ip c b) := by
    unfold Fault_Legacy_1_Opcode_01_CPUID_1
    reads_ud
  have f2 (j : Nat) : Prefix.ReadsUd i s j (Fault_Legacy_1_Opcode_01_CPUID_2 ip c b) := by
    unfold Fault_Legacy_1_Opcode_01_CPUID_2
    reads_ud
  have f3 (j : Nat) : Prefix.ReadsUd i s j (Fault_Legacy_1_Opcode_01_CPUID_3 ip c b) := by
    unfold Fault_Legacy_1_Opcode_01_CPUID_3
    reads_ud
  have f4 (j : Nat) : Prefix.ReadsUd i s j (Fault_Legacy_1_Opcode_01_CPUID_4 ip c b) := by
    unfold Fault_Legacy_1_Opcode_01_CPUID_4
    reads_ud
  have f5 (j : Nat) : Prefix.ReadsUd i s j (Fault_Legacy_1_Opcode_01_CPUID_5 ip c b) := by
    unfold Fault_Legacy_1_Opcode_01_CPUID_5
    reads_ud
  have f6 (j : Nat) : Prefix.ReadsUd i s j (Fault_Legacy_1_Opcode_01_CPUID_6 ip c b) := by
    unfold Fault_Legacy_1_Opcode_01_CPUID_6
    reads_ud
  exact Prefix.Stops.bind _ _ (f1 _) fun _ _ => Prefix.Stops.bind _ _ (f2 _) fun _ _ =>
    Prefix.Stops.bind _ _ (f3 _) fun _ _ => Prefix.Stops.bind _ _ (f4 _) fun _ _ =>
    Prefix.Stops.bind _ _ (f5 _) fun _ _ => Prefix.Stops.bind _ _ (f6 _) fun _ _ =>
    Prefix.Stops.report _ fun _ => rfl

theorem reserved (op : Opcode i s true c ip 0x01 n j keep)
    (h : TableCase i s .group7 c ip m n j k keep) (d : DecoderState inst i s)
    (hp : picked m = false) : PathReplay i s := by
  have form (z : BusCpu) (v : Prefix.Variant i s z) :
      (decoder true ip c).run (afterFetches z n) =
        some ((guards (conds c m) (unselected ip c m)).run (afterFetches z k)) := by
    refine (h.dispatch d.mode v).trans (congrArg some ?_)
    refine (reservedRun ip c _ _ m (h.read z v) (d.mode.after v k) (select_zero c m hp)).trans ?_
    rw [after_zero]
  cases hr : (conds c m).any (fun g => g true)
  · exact (op.stopsTotal d.ready (msg := "unimplemented feature: unselected instruction form")
      (by decide +kernel) (unselectedStops d.hardware.machine.env d.mode d.bytes ip c m)
      fun z v => (form z v).trans (congrArg some
        ((guards_run _ _ _ (d.mode.after v k)).trans
          (ite_eq_right (fun a => Bool.false_ne_true (hr.symm.trans a)))))).path
  · exact op.locked d k fun z v => (form z v).trans (congrArg some
      ((guards_run _ _ _ (d.mode.after v k)).trans (ite_eq_left hr)))

theorem decode (op : Opcode i s true c ip 0x01 n j keep)
    (h : TableCase i s .group7 c ip m n j k keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  by_cases hm : m.extractLsb' 6 2 = 3#2
  · by_cases hr4 : m.extractLsb' 3 3 = 4#3
    · exact (TableCase.WordSource.replay .msw h d extra hr4).path
    by_cases hr6 : m.extractLsb' 3 3 = 6#3
    · exact (TableCase.Load16.replay .lmsw h d extra hr6).path
    by_cases hr7 : m.extractLsb' 3 3 = 7#3
    · by_cases hq : m.extractLsb' 0 3 = 0#3
      · exact (h.swapgs d hm hr7 hq).path
      · refine reserved op h d ?_
        unfold picked
        rw [hm,hr7,beqFalse hq]
        all_goals rfl
    · refine reserved op h d ?_
      unfold picked
      rw [hm,beqFalse hr4,beqFalse hr6,beqFalse hr7]
      all_goals rfl
  · by_cases hr0 : m.extractLsb' 3 3 = 0#3
    · exact (h.storeTables d extra false hm (hr0.trans rfl)).path
    by_cases hr1 : m.extractLsb' 3 3 = 1#3
    · exact (h.storeTables d extra true hm (hr1.trans rfl)).path
    by_cases hr2 : m.extractLsb' 3 3 = 2#3
    · exact (h.loadTables d extra false hm (hr2.trans rfl)).path
    by_cases hr3 : m.extractLsb' 3 3 = 3#3
    · exact (h.loadTables d extra true hm (hr3.trans rfl)).path
    by_cases hr4 : m.extractLsb' 3 3 = 4#3
    · exact (TableCase.WordSource.replay .msw h d extra hr4).path
    by_cases hr6 : m.extractLsb' 3 3 = 6#3
    · exact (TableCase.Load16.replay .lmsw h d extra hr6).path
    by_cases hr7 : m.extractLsb' 3 3 = 7#3
    · exact (h.invlpg d extra hm hr7).path
    have hr5 := reg5 m hr0 hr1 hr2 hr3 hr4 hr6 hr7
    refine reserved op h d ?_
    unfold picked
    rw [beqFalse hm,hr5]
    all_goals rfl

end Seven

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context} {ip : Addr}
  {n j : Nat} {keep : Bool}

theorem Opcode.groupSeven (op : Opcode i s true c ip 0x01 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have hit : (0x01 : BitVec 8) ∈ (if true then tablesEscape else tablesPrimary) := by decide
  rcases op.tableCase d.ready d.mode d.bytes hit with done | ⟨g,m,k,h⟩
  · exact done.path
  have eq : g.code = 0x01 :=
    Except.ok.inj (congrArg Prod.fst ((h.op.read s (.self i s)).symm.trans (op.read s (.self i s))))
  cases g with
  | group7 => exact Seven.decode op h d extra
  | group6 | lar | lsl | fromSeg | toSeg => exact absurd eq (by decide)

end Kernel.Proofs.Direct.UserInstr
