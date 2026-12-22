import Kernel.Proofs.UserAccessMoveStop
import Kernel.Proofs.PrepPciSimdFeatures
import X86Proofs.Step.Decode.Legacy1OpcodeC3

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option pp.maxSteps 350

variable {s : BusCpu} {i : Fin 16} {ip : Addr} {c : Instruction_Context}
  {x b : BitVec 8} {n j : Nat} {keep esc : Bool}

private def ntTail (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit := do
  if (b[7:6] == 0b11 and ((← In_64Bit_Mode) and not c.osz_prefix_present and c.rex_w == 0b0 and c.rep_prefix == 0)) then
    liftM (Report_Invalid_Opcode)
  if (b[7:6] == 0b11 and ((← In_64Bit_Mode) and not c.osz_prefix_present and c.rex_w == 0b1 and c.rep_prefix == 0)) then
    liftM (Report_Invalid_Opcode)
  if (b[7:6] == 0b11 and ((← In_64Bit_Mode) and (not c.osz_prefix_present and (c.rep_prefix == 242 or c.rep_prefix == 243) or c.osz_prefix_present))) then
    liftM (Report_Invalid_Opcode)
  if (b[7:6] != 0b11 and ((← In_64Bit_Mode) and c.osz_prefix_present and (c.rep_prefix == 242 or c.rep_prefix == 243))) then
    liftM (Report_Invalid_Opcode)
  Unimplemented_Feature "unselected instruction form" false true

private theorem ntStop (c : Instruction_Context) (b : BitVec 8) : MoveStop (ntTail c b) := by
  unfold ntTail
  iterate 4
    refine MoveStop.mode _ ?_
    refine MoveStop.guard _ _ ?_
  exact MoveStop.last

private theorem ntNone (c : Instruction_Context) (b : BitVec 8)
    (no : b.extractLsb' 6 2 = 3#2 ∨ (c.osz_prefix_present = true ∧ c.rep_prefix ≠ 0)) :
    Select_Legacy_1_Opcode_C3 c true true b = .ok 0 := by
  rcases no with hm | ⟨osz,rep⟩
  · simp [Select_Legacy_1_Opcode_C3,x86_runtime,pure,Except.pure,hm,
      HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr]
  · simp [Select_Legacy_1_Opcode_C3,x86_runtime,pure,Except.pure,osz,rep,
      HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr]

private theorem nt0 (c : Instruction_Context) (b : BitVec 8)
    (hm : b.extractLsb' 6 2 ≠ 3#2) (hw : c.rex_w = 0)
    (pre : c.osz_prefix_present = false ∨ c.rep_prefix = 0) :
    Select_Legacy_1_Opcode_C3 c true true b = .ok 1 := by
  cases osz : c.osz_prefix_present
  · exact selectLegacy1OpcodeC3_run_of_w0_memory c osz hw b hm
  · have rep : c.rep_prefix = 0 := pre.resolve_left (by simp [osz])
    simp [Select_Legacy_1_Opcode_C3,x86_runtime,pure,Except.pure,osz,rep,hw,hm,
      HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr]

private theorem nt1 (c : Instruction_Context) (b : BitVec 8)
    (hm : b.extractLsb' 6 2 ≠ 3#2) (hw : c.rex_w = 1)
    (pre : c.osz_prefix_present = false ∨ c.rep_prefix = 0) :
    Select_Legacy_1_Opcode_C3 c true true b = .ok 2 := by
  cases osz : c.osz_prefix_present
  · exact selectLegacy1OpcodeC3_run_of_w1_memory c osz hw b hm
  · have rep : c.rep_prefix = 0 := pre.resolve_left (by simp [osz])
    simp [Select_Legacy_1_Opcode_C3,x86_runtime,pure,Except.pure,osz,rep,hw,hm,
      HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr]

variable [inst : Bindings]

theorem Opcode.moveC3 (op : Opcode i s true c ip 0xC3 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : PathReplay i s := by
  refine op.moveRM d (Decode_Legacy_1_Opcode_C3 ip c) ?_ ?_ ?_
  · exact fun z v => decodeLegacy1_run_of_opcodeC3 _ _ _ _ op.legacy.1.1.2.1
      (d.mode.after v j) (op.read z v)
  · intro z t e read
    unfold Decode_Legacy_1_Opcode_C3
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  intro b
  by_cases no : b.extractLsb' 6 2 = 3#2 ∨ (c.osz_prefix_present = true ∧ c.rep_prefix ≠ 0)
  · refine MoveSelection.stop (ntStop c b) ?_
    intro z t read mode f
    have se := Fx.sse2 d.hardware.machine.env t
    unfold Decode_Legacy_1_Opcode_C3
    spec_bind_rfl
    spec_bind_with read
    decoder_select t mode f [se] (ntNone c b no)
    rfl
  have hm : b.extractLsb' 6 2 ≠ 3#2 := fun eq => no (.inl eq)
  have pre : c.osz_prefix_present = false ∨ c.rep_prefix = 0 := by
    cases osz : c.osz_prefix_present
    · exact .inl rfl
    · exact .inr (Classical.byContradiction (fun ne => no (.inr ⟨osz,ne⟩)))
  rcases (show ∀ x : BitVec 1, x = 0 ∨ x = 1 by decide) c.rex_w with hw | hw
  · refine ⟨_,.inl (fun k => MoveStep.memC3_32 (n := k) (ip := BitVec.add ip 2#64) d extra op.legacy
      (fun _ => Canonical.afterModRM (op.low d)) _ (b.extractLsb' 3 3) (b.extractLsb' 0 3) hm),?_⟩
    intro z t read mode f
    have se := Fx.sse2 d.hardware.machine.env t
    unfold Decode_Legacy_1_Opcode_C3
    decode_modrm_form_sse2 z t ip read mode f se (nt0 c b hm hw pre)
  · refine ⟨_,.inl (fun k => MoveStep.memC3_64 (n := k) (ip := BitVec.add ip 2#64) d extra op.legacy
      (fun _ => Canonical.afterModRM (op.low d)) _ (b.extractLsb' 3 3) (b.extractLsb' 0 3) hm),?_⟩
    intro z t read mode f
    have se := Fx.sse2 d.hardware.machine.env t
    unfold Decode_Legacy_1_Opcode_C3
    decode_modrm_form_sse2 z t ip read mode f se (nt1 c b hm hw pre)

end Kernel.Proofs.Direct.UserInstr
