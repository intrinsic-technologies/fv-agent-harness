import Kernel.Proofs.PrepMsrUserInstrPortCheck

namespace Kernel.Proofs.Direct.UserInstr.Ports
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

def fetched (r : Result (BitVec 8)) (t : BusCpu) (a : Addr) (c : Instruction_Context) :
    Result Unit × BusCpu :=
  match r with
  | .error e => (.error e,t)
  | .ok _ => result t (BitVec.add a 1#64) c

private theorem wide (c : Instruction_Context) :
    let w : Int := if c.operand_size == 16 then 16 else 32
    w = 8 ∨ w = 16 ∨ w = 32 := by
  dsimp only
  split <;> decide

variable [inst : Bindings] {i : Fin 16} {s t : BusCpu} {r : Result (BitVec 8)}

set_option hygiene false in
local macro "select_port" dec:ident form:ident : tactic => `(tactic| (
  unfold $dec
  spec_bind_with mode
  spec_bind_rfl
  spec_bind_rfl!
  spec_bind_rfl
  refine (specM_bind_pure_unit_run _ s).trans ?_
  unfold $form))

set_option hygiene false in
local macro "port_dx" action:ident size:term : tactic => `(tactic| (
  spec_bind_with (show (DX : Walk.Action (BitVec 16)).run s =
    (.ok (s.GPR[2].extractLsb' 0 16),s) from rfl)
  spec_bind_rfl
  unfold result
  cases lock : c.lock_prefix_present
  · spec_bind_rfl
    exact $action (h.next (BitVec.add ip 1#64)) _ _ $size
  · rfl))

set_option hygiene false in
local macro "port_imm" action:ident size:term : tactic => `(tactic| (
  cases r with
  | error e => exact specM_bind_run_error _ _ read
  | ok b =>
    spec_bind_with read
    spec_bind_rfl
    spec_bind_rfl
    simp only [fetched,result]
    cases lock : c.lock_prefix_present
    · spec_bind_rfl
      exact $action (h.next (BitVec.add (BitVec.add ip 1#64) 1#64)) _ _ $size
    · rfl))

theorem decodeE4 (ip : Addr) (c : Instruction_Context) (mode : In64BitMode s)
    (h : Guarded inst i t) (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (r,t)) :
    (Decode_Legacy_0_Opcode_E4 ip c).run s = fetched r t (BitVec.add ip 1#64) c := by
  select_port Decode_Legacy_0_Opcode_E4 Instructions.IN_AL_IMMb
  port_imm Guarded.input (.inl rfl)

theorem decodeE5 (ip : Addr) (c : Instruction_Context) (mode : In64BitMode s)
    (h : Guarded inst i t) (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (r,t)) :
    (Decode_Legacy_0_Opcode_E5 ip c).run s = fetched r t (BitVec.add ip 1#64) c := by
  select_port Decode_Legacy_0_Opcode_E5 Instructions.IN_OeAX_IMMb
  port_imm Guarded.input (wide c)

theorem decodeE6 (ip : Addr) (c : Instruction_Context) (mode : In64BitMode s)
    (h : Guarded inst i t) (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (r,t)) :
    (Decode_Legacy_0_Opcode_E6 ip c).run s = fetched r t (BitVec.add ip 1#64) c := by
  select_port Decode_Legacy_0_Opcode_E6 Instructions.OUT_IMMb_AL
  port_imm Guarded.output (.inl rfl)

theorem decodeE7 (ip : Addr) (c : Instruction_Context) (mode : In64BitMode s)
    (h : Guarded inst i t) (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (r,t)) :
    (Decode_Legacy_0_Opcode_E7 ip c).run s = fetched r t (BitVec.add ip 1#64) c := by
  select_port Decode_Legacy_0_Opcode_E7 Instructions.OUT_IMMb_OeAX
  port_imm Guarded.output (wide c)

theorem decodeEC (ip : Addr) (c : Instruction_Context) (mode : In64BitMode s)
    (h : Guarded inst i s) :
    (Decode_Legacy_0_Opcode_EC ip c).run s = result s (BitVec.add ip 1#64) c := by
  select_port Decode_Legacy_0_Opcode_EC Instructions.IN_AL_DX
  port_dx Guarded.input (.inl rfl)

theorem decodeED (ip : Addr) (c : Instruction_Context) (mode : In64BitMode s)
    (h : Guarded inst i s) :
    (Decode_Legacy_0_Opcode_ED ip c).run s = result s (BitVec.add ip 1#64) c := by
  select_port Decode_Legacy_0_Opcode_ED Instructions.IN_OeAX_DX
  port_dx Guarded.input (wide c)

theorem decodeEE (ip : Addr) (c : Instruction_Context) (mode : In64BitMode s)
    (h : Guarded inst i s) :
    (Decode_Legacy_0_Opcode_EE ip c).run s = result s (BitVec.add ip 1#64) c := by
  select_port Decode_Legacy_0_Opcode_EE Instructions.OUT_DX_AL
  port_dx Guarded.output (.inl rfl)

theorem decodeEF (ip : Addr) (c : Instruction_Context) (mode : In64BitMode s)
    (h : Guarded inst i s) :
    (Decode_Legacy_0_Opcode_EF ip c).run s = result s (BitVec.add ip 1#64) c := by
  select_port Decode_Legacy_0_Opcode_EF Instructions.OUT_DX_OeAX
  port_dx Guarded.output (wide c)

end Kernel.Proofs.Direct.UserInstr.Ports
