import Kernel.Proofs.UserAccessMoves
import Kernel.Proofs.UserInstrOperandState
import Kernel.Proofs.UserInstrGroupOne80
import Kernel.Proofs.UserInstrGroupOne81
import Kernel.Proofs.UserInstrGroupOne83
import X86Proofs.Step.Decode.Legacy0Opcode80
import X86Proofs.Step.Decode.Legacy0Opcode81
import X86Proofs.Step.Decode.Legacy0Opcode83

namespace Kernel.Proofs.Direct.UserInstr.GroupOne
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open GroupTwo
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {n j : Nat} {ip : Addr}
  {c : Instruction_Context} {keep : Bool}

theorem op80 (op : Opcode i s false c ip 0x80 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  refine formRM op d (Decode_Legacy_0_Opcode_80 ip c) ?_ ?_ ?_
  · exact fun z v => decodeLegacy0_run_of_opcode80 _ _ _ _ op.legacy.1.1.2.1
      (op.read z v) (d.mode.after v j)
  · intro z t e read
    unfold Decode_Legacy_0_Opcode_80
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  intro b
  by_cases hm : b.extractLsb' 6 2 = 3#2
  · rcases regCases (b.extractLsb' 3 3) with h | h | h | h | h | h | h | h
    · exact ⟨_,fun _ => Accepts.ADD_GPR8_IMMb_80r0 d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0Opcode80_run_of_r0_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.OR_GPR8_IMMb_80r1 d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0Opcode80_run_of_r1_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.ADC_GPR8_IMMb_80r2 d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0Opcode80_run_of_r2_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SBB_GPR8_IMMb_80r3 d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0Opcode80_run_of_r3_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.AND_GPR8_IMMb_80r4 d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0Opcode80_run_of_r4_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SUB_GPR8_IMMb_80r5 d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0Opcode80_run_of_r5_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.XOR_GPR8_IMMb_80r6 d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0Opcode80_run_of_r6_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.CMP_GPR8_IMMb_80r7 d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0Opcode80_run_of_r7_register z t ip c b hm h mode f read⟩
  · rcases regCases (b.extractLsb' 3 3) with h | h | h | h | h | h | h | h
    · cases lock : c.lock_prefix_present
      · exact ⟨_,fun _ => Accepts.ADD_MEMb_IMMb_80r0 d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode80_run_of_r0_memory z t ip c b hm h lock mode f read⟩
      · exact ⟨_,fun _ => Accepts.ADD_LOCK_MEMb_IMMb_80r0 d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode80_run_of_r0_memory_lock z t ip c b hm h lock mode f read⟩
    · cases lock : c.lock_prefix_present
      · exact ⟨_,fun _ => Accepts.OR_MEMb_IMMb_80r1 d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode80_run_of_r1_memory z t ip c b hm h lock mode f read⟩
      · exact ⟨_,fun _ => Accepts.OR_LOCK_MEMb_IMMb_80r1 d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode80_run_of_r1_memory_lock z t ip c b hm h lock mode f read⟩
    · cases lock : c.lock_prefix_present
      · exact ⟨_,fun _ => Accepts.ADC_MEMb_IMMb_80r2 d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode80_run_of_r2_memory z t ip c b hm h lock mode f read⟩
      · exact ⟨_,fun _ => Accepts.ADC_LOCK_MEMb_IMMb_80r2 d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode80_run_of_r2_memory_lock z t ip c b hm h lock mode f read⟩
    · cases lock : c.lock_prefix_present
      · exact ⟨_,fun _ => Accepts.SBB_MEMb_IMMb_80r3 d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode80_run_of_r3_memory z t ip c b hm h lock mode f read⟩
      · exact ⟨_,fun _ => Accepts.SBB_LOCK_MEMb_IMMb_80r3 d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode80_run_of_r3_memory_lock z t ip c b hm h lock mode f read⟩
    · cases lock : c.lock_prefix_present
      · exact ⟨_,fun _ => Accepts.AND_MEMb_IMMb_80r4 d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode80_run_of_r4_memory z t ip c b hm h lock mode f read⟩
      · exact ⟨_,fun _ => Accepts.AND_LOCK_MEMb_IMMb_80r4 d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode80_run_of_r4_memory_lock z t ip c b hm h lock mode f read⟩
    · cases lock : c.lock_prefix_present
      · exact ⟨_,fun _ => Accepts.SUB_MEMb_IMMb_80r5 d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode80_run_of_r5_memory z t ip c b hm h lock mode f read⟩
      · exact ⟨_,fun _ => Accepts.SUB_LOCK_MEMb_IMMb_80r5 d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode80_run_of_r5_memory_lock z t ip c b hm h lock mode f read⟩
    · cases lock : c.lock_prefix_present
      · exact ⟨_,fun _ => Accepts.XOR_MEMb_IMMb_80r6 d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode80_run_of_r6_memory z t ip c b hm h lock mode f read⟩
      · exact ⟨_,fun _ => Accepts.XOR_LOCK_MEMb_IMMb_80r6 d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode80_run_of_r6_memory_lock z t ip c b hm h lock mode f read⟩
    · exact ⟨_,fun _ => Accepts.CMP_MEMb_IMMb_80r7 d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0Opcode80_run_of_r7_memory z t ip c b hm h mode f read⟩

theorem op81 (op : Opcode i s false c ip 0x81 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  refine formRM op d (Decode_Legacy_0_Opcode_81 ip c) ?_ ?_ ?_
  · exact fun z v => decodeLegacy0_run_of_opcode81 _ _ _ _ op.legacy.1.1.2.1
      (op.read z v) (d.mode.after v j)
  · intro z t e read
    unfold Decode_Legacy_0_Opcode_81
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  intro b
  by_cases hm : b.extractLsb' 6 2 = 3#2
  · rcases regCases (b.extractLsb' 3 3) with h | h | h | h | h | h | h | h
    · exact ⟨_,fun _ => Accepts.ADD_GPRv_IMMz d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0Opcode81_run_of_r0_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.OR_GPRv_IMMz d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0Opcode81_run_of_r1_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.ADC_GPRv_IMMz d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0Opcode81_run_of_r2_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SBB_GPRv_IMMz d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0Opcode81_run_of_r3_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.AND_GPRv_IMMz d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0Opcode81_run_of_r4_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SUB_GPRv_IMMz d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0Opcode81_run_of_r5_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.XOR_GPRv_IMMz d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0Opcode81_run_of_r6_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.CMP_GPRv_IMMz d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0Opcode81_run_of_r7_register z t ip c b hm h mode f read⟩
  · rcases regCases (b.extractLsb' 3 3) with h | h | h | h | h | h | h | h
    · cases lock : c.lock_prefix_present
      · exact ⟨_,fun _ => Accepts.ADD_MEMv_IMMz d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode81_run_of_r0_memory z t ip c b hm h lock mode f read⟩
      · exact ⟨_,fun _ => Accepts.ADD_LOCK_MEMv_IMMz d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode81_run_of_r0_memory_lock z t ip c b hm h lock mode f read⟩
    · cases lock : c.lock_prefix_present
      · exact ⟨_,fun _ => Accepts.OR_MEMv_IMMz d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode81_run_of_r1_memory z t ip c b hm h lock mode f read⟩
      · exact ⟨_,fun _ => Accepts.OR_LOCK_MEMv_IMMz d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode81_run_of_r1_memory_lock z t ip c b hm h lock mode f read⟩
    · cases lock : c.lock_prefix_present
      · exact ⟨_,fun _ => Accepts.ADC_MEMv_IMMz d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode81_run_of_r2_memory z t ip c b hm h lock mode f read⟩
      · exact ⟨_,fun _ => Accepts.ADC_LOCK_MEMv_IMMz d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode81_run_of_r2_memory_lock z t ip c b hm h lock mode f read⟩
    · cases lock : c.lock_prefix_present
      · exact ⟨_,fun _ => Accepts.SBB_MEMv_IMMz d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode81_run_of_r3_memory z t ip c b hm h lock mode f read⟩
      · exact ⟨_,fun _ => Accepts.SBB_LOCK_MEMv_IMMz d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode81_run_of_r3_memory_lock z t ip c b hm h lock mode f read⟩
    · cases lock : c.lock_prefix_present
      · exact ⟨_,fun _ => Accepts.AND_MEMv_IMMz d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode81_run_of_r4_memory z t ip c b hm h lock mode f read⟩
      · exact ⟨_,fun _ => Accepts.AND_LOCK_MEMv_IMMz d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode81_run_of_r4_memory_lock z t ip c b hm h lock mode f read⟩
    · cases lock : c.lock_prefix_present
      · exact ⟨_,fun _ => Accepts.SUB_MEMv_IMMz d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode81_run_of_r5_memory z t ip c b hm h lock mode f read⟩
      · exact ⟨_,fun _ => Accepts.SUB_LOCK_MEMv_IMMz d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode81_run_of_r5_memory_lock z t ip c b hm h lock mode f read⟩
    · cases lock : c.lock_prefix_present
      · exact ⟨_,fun _ => Accepts.XOR_MEMv_IMMz d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode81_run_of_r6_memory z t ip c b hm h lock mode f read⟩
      · exact ⟨_,fun _ => Accepts.XOR_LOCK_MEMv_IMMz d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode81_run_of_r6_memory_lock z t ip c b hm h lock mode f read⟩
    · exact ⟨_,fun _ => Accepts.CMP_MEMv_IMMz d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0Opcode81_run_of_r7_memory z t ip c b hm h mode f read⟩

theorem op83 (op : Opcode i s false c ip 0x83 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  refine formRM op d (Decode_Legacy_0_Opcode_83 ip c) ?_ ?_ ?_
  · exact fun z v => decodeLegacy0_run_of_opcode83 _ _ _ _ op.legacy.1.1.2.1
      (op.read z v) (d.mode.after v j)
  · intro z t e read
    unfold Decode_Legacy_0_Opcode_83
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  intro b
  by_cases hm : b.extractLsb' 6 2 = 3#2
  · rcases regCases (b.extractLsb' 3 3) with h | h | h | h | h | h | h | h
    · exact ⟨_,fun _ => Accepts.ADD_GPRv_IMMb d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0Opcode83_run_of_r0_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.OR_GPRv_IMMb d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0Opcode83_run_of_r1_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.ADC_GPRv_IMMb d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0Opcode83_run_of_r2_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SBB_GPRv_IMMb d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0Opcode83_run_of_r3_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.AND_GPRv_IMMb d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0Opcode83_run_of_r4_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SUB_GPRv_IMMb d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0Opcode83_run_of_r5_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.XOR_GPRv_IMMb d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0Opcode83_run_of_r6_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.CMP_GPRv_IMMb d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0Opcode83_run_of_r7_register z t ip c b hm h mode f read⟩
  · rcases regCases (b.extractLsb' 3 3) with h | h | h | h | h | h | h | h
    · cases lock : c.lock_prefix_present
      · exact ⟨_,fun _ => Accepts.ADD_MEMv_IMMb d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode83_run_of_r0_memory z t ip c b hm h lock mode f read⟩
      · exact ⟨_,fun _ => Accepts.ADD_LOCK_MEMv_IMMb d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode83_run_of_r0_memory_lock z t ip c b hm h lock mode f read⟩
    · cases lock : c.lock_prefix_present
      · exact ⟨_,fun _ => Accepts.OR_MEMv_IMMb d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode83_run_of_r1_memory z t ip c b hm h lock mode f read⟩
      · exact ⟨_,fun _ => Accepts.OR_LOCK_MEMv_IMMb d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode83_run_of_r1_memory_lock z t ip c b hm h lock mode f read⟩
    · cases lock : c.lock_prefix_present
      · exact ⟨_,fun _ => Accepts.ADC_MEMv_IMMb d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode83_run_of_r2_memory z t ip c b hm h lock mode f read⟩
      · exact ⟨_,fun _ => Accepts.ADC_LOCK_MEMv_IMMb d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode83_run_of_r2_memory_lock z t ip c b hm h lock mode f read⟩
    · cases lock : c.lock_prefix_present
      · exact ⟨_,fun _ => Accepts.SBB_MEMv_IMMb d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode83_run_of_r3_memory z t ip c b hm h lock mode f read⟩
      · exact ⟨_,fun _ => Accepts.SBB_LOCK_MEMv_IMMb d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode83_run_of_r3_memory_lock z t ip c b hm h lock mode f read⟩
    · cases lock : c.lock_prefix_present
      · exact ⟨_,fun _ => Accepts.AND_MEMv_IMMb d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode83_run_of_r4_memory z t ip c b hm h lock mode f read⟩
      · exact ⟨_,fun _ => Accepts.AND_LOCK_MEMv_IMMb d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode83_run_of_r4_memory_lock z t ip c b hm h lock mode f read⟩
    · cases lock : c.lock_prefix_present
      · exact ⟨_,fun _ => Accepts.SUB_MEMv_IMMb d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode83_run_of_r5_memory z t ip c b hm h lock mode f read⟩
      · exact ⟨_,fun _ => Accepts.SUB_LOCK_MEMv_IMMb d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode83_run_of_r5_memory_lock z t ip c b hm h lock mode f read⟩
    · cases lock : c.lock_prefix_present
      · exact ⟨_,fun _ => Accepts.XOR_MEMv_IMMb d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode83_run_of_r6_memory z t ip c b hm h lock mode f read⟩
      · exact ⟨_,fun _ => Accepts.XOR_LOCK_MEMv_IMMb d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
          decodeLegacy0Opcode83_run_of_r6_memory_lock z t ip c b hm h lock mode f read⟩
    · exact ⟨_,fun _ => Accepts.CMP_MEMv_IMMb d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0Opcode83_run_of_r7_memory z t ip c b hm h mode f read⟩

end Kernel.Proofs.Direct.UserInstr.GroupOne

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false

theorem Opcode.groupOne [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (hit : x ∈ [0x80,0x81,0x83]) :
    PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl
  · exact GroupOne.op80 op d extra
  · exact GroupOne.op81 op d extra
  · exact GroupOne.op83 op d extra

end Kernel.Proofs.Direct.UserInstr
