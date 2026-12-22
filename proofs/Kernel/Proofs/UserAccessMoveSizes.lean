import Kernel.Proofs.UserAccessMoveSelect
import X86Proofs.Step.Decode.Legacy0Opcode63
import X86Proofs.Step.Decode.Legacy1OpcodeB7
import X86Proofs.Step.Decode.Legacy1OpcodeBF

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option pp.maxSteps 350

variable [inst : Bindings] {s : BusCpu} {i : Fin 16} {ip : Addr} {c : Instruction_Context}
  {x b : BitVec 8} {n j : Nat} {keep esc : Bool}

theorem Opcode.move63 (op : Opcode i s false c ip 0x63 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : PathReplay i s := by
  refine op.moveRM d (Decode_Legacy_0_Opcode_63 ip c) ?_ ?_ ?_
  · exact fun z v => decodeLegacy0_run_of_opcode63 _ _ _ _ op.legacy.1.1.2.1
      (op.read z v) (d.mode.after v j)
  · intro z t e read
    unfold Decode_Legacy_0_Opcode_63
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  intro b
  by_cases hm : b.extractLsb' 6 2 = 3#2
  · refine ⟨_,.inl (fun k => MoveStep.reg63 (n := k) (c := c) d op.legacy
        (Canonical.next (op.low d) (k := 2) (by decide)) (b.extractLsb' 3 3) (b.extractLsb' 0 3)),?_⟩
    intro z t read mode f
    exact decodeLegacy0Opcode63_run_of_register z t ip c b hm mode f read
  rcases (show ∀ x : BitVec 1, x = 0 ∨ x = 1 by decide) c.rex_w with hw | hw
  · refine ⟨_,.inl (fun k => MoveStep.mem63_z (n := k) (ip := BitVec.add ip 2#64) d extra op.legacy
      (fun _ => Canonical.afterModRM (op.low d)) _ (b.extractLsb' 3 3) (b.extractLsb' 0 3) hm),?_⟩
    intro z t read mode f
    exact decodeLegacy0Opcode63_run_of_memory z t ip c b hm hw mode f read
  · refine ⟨_,.inl (fun k => MoveStep.mem63_64 (n := k) (ip := BitVec.add ip 2#64) d extra op.legacy
      (fun _ => Canonical.afterModRM (op.low d)) _ (b.extractLsb' 3 3) (b.extractLsb' 0 3) hm),?_⟩
    intro z t read mode f
    exact decodeLegacy0Opcode63_run_of_memory64 z t ip c b hm hw mode f read

theorem Opcode.moveB7 (op : Opcode i s true c ip 0xB7 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : PathReplay i s := by
  refine op.moveRM d (Decode_Legacy_1_Opcode_B7 ip c) ?_ ?_ ?_
  · exact fun z v => decodeLegacy1_run_of_opcodeB7 _ _ _ _ op.legacy.1.1.2.1
      (d.mode.after v j) (op.read z v)
  · intro z t e read
    unfold Decode_Legacy_1_Opcode_B7
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  intro b
  by_cases hm : b.extractLsb' 6 2 = 3#2
  · refine ⟨_,.inl (fun k => MoveStep.regB7 (n := k) (c := c) d op.legacy
        (Canonical.next (op.low d) (k := 2) (by decide)) (b.extractLsb' 3 3) (b.extractLsb' 0 3)),?_⟩
    intro z t read mode f
    exact decodeLegacy1OpcodeB7_run_of_register z t ip c b hm mode f read
  rcases (show ∀ x : BitVec 1, x = 0 ∨ x = 1 by decide) c.rex_w with hw | hw
  · cases osz : c.osz_prefix_present
    · refine ⟨_,.inl (fun k => MoveStep.memB7_32 (n := k) (ip := BitVec.add ip 2#64) d extra op.legacy
        (fun _ => Canonical.afterModRM (op.low d)) _ (b.extractLsb' 3 3) (b.extractLsb' 0 3) hm),?_⟩
      intro z t read mode f
      exact decodeLegacy1OpcodeB7_run_of_memory32 z t ip c b hm osz hw mode f read
    · refine ⟨_,.inl (fun k => MoveStep.memB7_16 (n := k) (ip := BitVec.add ip 2#64) d extra op.legacy
        (fun _ => Canonical.afterModRM (op.low d)) _ (b.extractLsb' 3 3) (b.extractLsb' 0 3) hm),?_⟩
      intro z t read mode f
      exact decodeLegacy1OpcodeB7_run_of_memory16 z t ip c b hm osz hw mode f read
  · refine ⟨_,.inl (fun k => MoveStep.memB7_64 (n := k) (ip := BitVec.add ip 2#64) d extra op.legacy
      (fun _ => Canonical.afterModRM (op.low d)) _ (b.extractLsb' 3 3) (b.extractLsb' 0 3) hm),?_⟩
    intro z t read mode f
    exact decodeLegacy1OpcodeB7_run_of_memory64 z t ip c b hm hw mode f read

theorem Opcode.moveBF (op : Opcode i s true c ip 0xBF n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : PathReplay i s := by
  refine op.moveRM d (Decode_Legacy_1_Opcode_BF ip c) ?_ ?_ ?_
  · exact fun z v => decodeLegacy1_run_of_opcodeBF _ _ _ _ op.legacy.1.1.2.1
      (d.mode.after v j) (op.read z v)
  · intro z t e read
    unfold Decode_Legacy_1_Opcode_BF
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  intro b
  by_cases hm : b.extractLsb' 6 2 = 3#2
  · refine ⟨_,.inl (fun k => MoveStep.regBF (n := k) (c := c) d op.legacy
        (Canonical.next (op.low d) (k := 2) (by decide)) (b.extractLsb' 3 3) (b.extractLsb' 0 3)),?_⟩
    intro z t read mode f
    exact decodeLegacy1OpcodeBF_run_of_register z t ip c b hm mode f read
  rcases (show ∀ x : BitVec 1, x = 0 ∨ x = 1 by decide) c.rex_w with hw | hw
  · cases osz : c.osz_prefix_present
    · refine ⟨_,.inl (fun k => MoveStep.memBF_32 (n := k) (ip := BitVec.add ip 2#64) d extra op.legacy
        (fun _ => Canonical.afterModRM (op.low d)) _ (b.extractLsb' 3 3) (b.extractLsb' 0 3) hm),?_⟩
      intro z t read mode f
      exact decodeLegacy1OpcodeBF_run_of_memory32 z t ip c b hm osz hw mode f read
    · refine ⟨_,.inl (fun k => MoveStep.memBF_16 (n := k) (ip := BitVec.add ip 2#64) d extra op.legacy
        (fun _ => Canonical.afterModRM (op.low d)) _ (b.extractLsb' 3 3) (b.extractLsb' 0 3) hm),?_⟩
      intro z t read mode f
      exact decodeLegacy1OpcodeBF_run_of_memory16 z t ip c b hm osz hw mode f read
  · refine ⟨_,.inl (fun k => MoveStep.memBF_64 (n := k) (ip := BitVec.add ip 2#64) d extra op.legacy
      (fun _ => Canonical.afterModRM (op.low d)) _ (b.extractLsb' 3 3) (b.extractLsb' 0 3) hm),?_⟩
    intro z t read mode f
    exact decodeLegacy1OpcodeBF_run_of_memory64 z t ip c b hm hw mode f read

end Kernel.Proofs.Direct.UserInstr
