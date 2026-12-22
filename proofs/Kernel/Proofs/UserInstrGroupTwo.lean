import Kernel.Proofs.UserAccessMoves
import Kernel.Proofs.UserInstrOperandState
import Kernel.Proofs.UserInstrGroupTwoRotate
import Kernel.Proofs.UserInstrGroupTwoShift
import X86Proofs.Step.Decode.Legacy0OpcodeC0
import X86Proofs.Step.Decode.Legacy0OpcodeC1
import X86Proofs.Step.Decode.Legacy0OpcodeD0
import X86Proofs.Step.Decode.Legacy0OpcodeD1
import X86Proofs.Step.Decode.Legacy0OpcodeD2
import X86Proofs.Step.Decode.Legacy0OpcodeD3

namespace Kernel.Proofs.Direct.UserInstr.GroupTwo
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {n j : Nat} {ip : Addr}
  {c : Instruction_Context} {keep : Bool}

theorem opC0 (op : Opcode i s false c ip 0xC0 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  refine formRM op d (Decode_Legacy_0_Opcode_C0 ip c) ?_ ?_ ?_
  · exact fun z v => decodeLegacy0_run_of_opcodeC0 _ _ _ _ op.legacy.1.1.2.1
      (op.read z v) (d.mode.after v j)
  · intro z t e read
    unfold Decode_Legacy_0_Opcode_C0
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  intro b
  by_cases hm : b.extractLsb' 6 2 = 3#2
  · rcases regCases (b.extractLsb' 3 3) with h | h | h | h | h | h | h | h
    · exact ⟨_,fun _ => Accepts.ROL_GPR8_IMMb d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeC0_run_of_rol_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.ROR_GPR8_IMMb d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeC0_run_of_ror_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.RCL_GPR8_IMMb d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeC0_run_of_rcl_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.RCR_GPR8_IMMb d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeC0_run_of_rcr_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHL_GPR8_IMMb_C0r4 d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeC0_run_of_shl_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHR_GPR8_IMMb d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeC0_run_of_shr_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHL_GPR8_IMMb_C0r6 d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeC0_run_of_sal_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SAR_GPR8_IMMb d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeC0_run_of_sar_register z t ip c b hm h mode f read⟩
  · rcases regCases (b.extractLsb' 3 3) with h | h | h | h | h | h | h | h
    · exact ⟨_,fun _ => Accepts.ROL_MEMb_IMMb d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeC0_run_of_rol_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.ROR_MEMb_IMMb d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeC0_run_of_ror_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.RCL_MEMb_IMMb d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeC0_run_of_rcl_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.RCR_MEMb_IMMb d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeC0_run_of_rcr_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHL_MEMb_IMMb_C0r4 d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeC0_run_of_shl_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHR_MEMb_IMMb d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeC0_run_of_shr_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHL_MEMb_IMMb_C0r6 d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeC0_run_of_sal_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SAR_MEMb_IMMb d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeC0_run_of_sar_memory z t ip c b hm h mode f read⟩

theorem opC1 (op : Opcode i s false c ip 0xC1 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  refine formRM op d (Decode_Legacy_0_Opcode_C1 ip c) ?_ ?_ ?_
  · exact fun z v => decodeLegacy0_run_of_opcodeC1 _ _ _ _ op.legacy.1.1.2.1
      (op.read z v) (d.mode.after v j)
  · intro z t e read
    unfold Decode_Legacy_0_Opcode_C1
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  intro b
  by_cases hm : b.extractLsb' 6 2 = 3#2
  · rcases regCases (b.extractLsb' 3 3) with h | h | h | h | h | h | h | h
    · exact ⟨_,fun _ => Accepts.ROL_GPRv_IMMb d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeC1_run_of_rol_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.ROR_GPRv_IMMb d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeC1_run_of_ror_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.RCL_GPRv_IMMb d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeC1_run_of_rcl_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.RCR_GPRv_IMMb d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeC1_run_of_rcr_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHL_GPRv_IMMb_C1r4 d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeC1_run_of_shl_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHR_GPRv_IMMb d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeC1_run_of_shr_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHL_GPRv_IMMb_C1r6 d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeC1_run_of_sal_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SAR_GPRv_IMMb d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeC1_run_of_sar_register z t ip c b hm h mode f read⟩
  · rcases regCases (b.extractLsb' 3 3) with h | h | h | h | h | h | h | h
    · exact ⟨_,fun _ => Accepts.ROL_MEMv_IMMb d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeC1_run_of_rol_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.ROR_MEMv_IMMb d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeC1_run_of_ror_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.RCL_MEMv_IMMb d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeC1_run_of_rcl_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.RCR_MEMv_IMMb d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeC1_run_of_rcr_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHL_MEMv_IMMb_C1r4 d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeC1_run_of_shl_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHR_MEMv_IMMb d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeC1_run_of_shr_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHL_MEMv_IMMb_C1r6 d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeC1_run_of_sal_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SAR_MEMv_IMMb d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeC1_run_of_sar_memory z t ip c b hm h mode f read⟩

theorem opD0 (op : Opcode i s false c ip 0xD0 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  refine formRM op d (Decode_Legacy_0_Opcode_D0 ip c) ?_ ?_ ?_
  · exact fun z v => decodeLegacy0_run_of_opcodeD0 _ _ _ _ op.legacy.1.1.2.1
      (op.read z v) (d.mode.after v j)
  · intro z t e read
    unfold Decode_Legacy_0_Opcode_D0
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  intro b
  by_cases hm : b.extractLsb' 6 2 = 3#2
  · rcases regCases (b.extractLsb' 3 3) with h | h | h | h | h | h | h | h
    · exact ⟨_,fun _ => Accepts.ROL_GPR8_ONE d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD0_run_of_rol_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.ROR_GPR8_ONE d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD0_run_of_ror_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.RCL_GPR8_ONE d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD0_run_of_rcl_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.RCR_GPR8_ONE d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD0_run_of_rcr_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHL_GPR8_ONE_D0r4 d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD0_run_of_shl_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHR_GPR8_ONE d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD0_run_of_shr_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHL_GPR8_ONE_D0r6 d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD0_run_of_sal_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SAR_GPR8_ONE d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD0_run_of_sar_register z t ip c b hm h mode f read⟩
  · rcases regCases (b.extractLsb' 3 3) with h | h | h | h | h | h | h | h
    · exact ⟨_,fun _ => Accepts.ROL_MEMb_ONE d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD0_run_of_rol_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.ROR_MEMb_ONE d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD0_run_of_ror_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.RCL_MEMb_ONE d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD0_run_of_rcl_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.RCR_MEMb_ONE d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD0_run_of_rcr_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHL_MEMb_ONE_D0r4 d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD0_run_of_shl_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHR_MEMb_ONE d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD0_run_of_shr_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHL_MEMb_ONE_D0r6 d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD0_run_of_sal_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SAR_MEMb_ONE d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD0_run_of_sar_memory z t ip c b hm h mode f read⟩

theorem opD1 (op : Opcode i s false c ip 0xD1 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  refine formRM op d (Decode_Legacy_0_Opcode_D1 ip c) ?_ ?_ ?_
  · exact fun z v => decodeLegacy0_run_of_opcodeD1 _ _ _ _ op.legacy.1.1.2.1
      (op.read z v) (d.mode.after v j)
  · intro z t e read
    unfold Decode_Legacy_0_Opcode_D1
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  intro b
  by_cases hm : b.extractLsb' 6 2 = 3#2
  · rcases regCases (b.extractLsb' 3 3) with h | h | h | h | h | h | h | h
    · exact ⟨_,fun _ => Accepts.ROL_GPRv_ONE d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD1_run_of_rol_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.ROR_GPRv_ONE d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD1_run_of_ror_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.RCL_GPRv_ONE d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD1_run_of_rcl_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.RCR_GPRv_ONE d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD1_run_of_rcr_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHL_GPRv_ONE_D1r4 d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD1_run_of_shl_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHR_GPRv_ONE d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD1_run_of_shr_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHL_GPRv_ONE_D1r6 d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD1_run_of_sal_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SAR_GPRv_ONE d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD1_run_of_sar_register z t ip c b hm h mode f read⟩
  · rcases regCases (b.extractLsb' 3 3) with h | h | h | h | h | h | h | h
    · exact ⟨_,fun _ => Accepts.ROL_MEMv_ONE d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD1_run_of_rol_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.ROR_MEMv_ONE d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD1_run_of_ror_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.RCL_MEMv_ONE d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD1_run_of_rcl_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.RCR_MEMv_ONE d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD1_run_of_rcr_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHL_MEMv_ONE_D1r4 d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD1_run_of_shl_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHR_MEMv_ONE d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD1_run_of_shr_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHL_MEMv_ONE_D1r6 d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD1_run_of_sal_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SAR_MEMv_ONE d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD1_run_of_sar_memory z t ip c b hm h mode f read⟩

theorem opD2 (op : Opcode i s false c ip 0xD2 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  refine formRM op d (Decode_Legacy_0_Opcode_D2 ip c) ?_ ?_ ?_
  · exact fun z v => decodeLegacy0_run_of_opcodeD2 _ _ _ _ op.legacy.1.1.2.1
      (op.read z v) (d.mode.after v j)
  · intro z t e read
    unfold Decode_Legacy_0_Opcode_D2
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  intro b
  by_cases hm : b.extractLsb' 6 2 = 3#2
  · rcases regCases (b.extractLsb' 3 3) with h | h | h | h | h | h | h | h
    · exact ⟨_,fun _ => Accepts.ROL_GPR8_CL d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD2_run_of_rol_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.ROR_GPR8_CL d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD2_run_of_ror_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.RCL_GPR8_CL d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD2_run_of_rcl_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.RCR_GPR8_CL d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD2_run_of_rcr_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHL_GPR8_CL_D2r4 d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD2_run_of_shl_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHR_GPR8_CL d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD2_run_of_shr_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHL_GPR8_CL_D2r6 d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD2_run_of_sal_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SAR_GPR8_CL d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD2_run_of_sar_register z t ip c b hm h mode f read⟩
  · rcases regCases (b.extractLsb' 3 3) with h | h | h | h | h | h | h | h
    · exact ⟨_,fun _ => Accepts.ROL_MEMb_CL d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD2_run_of_rol_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.ROR_MEMb_CL d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD2_run_of_ror_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.RCL_MEMb_CL d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD2_run_of_rcl_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.RCR_MEMb_CL d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD2_run_of_rcr_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHL_MEMb_CL_D2r4 d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD2_run_of_shl_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHR_MEMb_CL d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD2_run_of_shr_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHL_MEMb_CL_D2r6 d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD2_run_of_sal_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SAR_MEMb_CL d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD2_run_of_sar_memory z t ip c b hm h mode f read⟩

theorem opD3 (op : Opcode i s false c ip 0xD3 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  refine formRM op d (Decode_Legacy_0_Opcode_D3 ip c) ?_ ?_ ?_
  · exact fun z v => decodeLegacy0_run_of_opcodeD3 _ _ _ _ op.legacy.1.1.2.1
      (op.read z v) (d.mode.after v j)
  · intro z t e read
    unfold Decode_Legacy_0_Opcode_D3
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  intro b
  by_cases hm : b.extractLsb' 6 2 = 3#2
  · rcases regCases (b.extractLsb' 3 3) with h | h | h | h | h | h | h | h
    · exact ⟨_,fun _ => Accepts.ROL_GPRv_CL d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD3_run_of_rol_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.ROR_GPRv_CL d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD3_run_of_ror_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.RCL_GPRv_CL d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD3_run_of_rcl_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.RCR_GPRv_CL d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD3_run_of_rcr_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHL_GPRv_CL_D3r4 d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD3_run_of_shl_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHR_GPRv_CL d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD3_run_of_shr_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHL_GPRv_CL_D3r6 d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD3_run_of_sal_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SAR_GPRv_CL d (b.extractLsb' 0 3),fun z t read mode f =>
        decodeLegacy0OpcodeD3_run_of_sar_register z t ip c b hm h mode f read⟩
  · rcases regCases (b.extractLsb' 3 3) with h | h | h | h | h | h | h | h
    · exact ⟨_,fun _ => Accepts.ROL_MEMv_CL d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD3_run_of_rol_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.ROR_MEMv_CL d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD3_run_of_ror_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.RCL_MEMv_CL d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD3_run_of_rcl_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.RCR_MEMv_CL d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD3_run_of_rcr_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHL_MEMv_CL_D3r4 d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD3_run_of_shl_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHR_MEMv_CL d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD3_run_of_shr_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SHL_MEMv_CL_D3r6 d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD3_run_of_sal_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Accepts.SAR_MEMv_CL d extra (b.extractLsb' 6 2) (b.extractLsb' 0 3) hm,fun z t read mode f =>
        decodeLegacy0OpcodeD3_run_of_sar_memory z t ip c b hm h mode f read⟩

end Kernel.Proofs.Direct.UserInstr.GroupTwo

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false

theorem Opcode.groupTwo [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (hit : x ∈ [0xc0,0xc1,0xd0,0xd1,0xd2,0xd3]) :
    PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl
  · exact GroupTwo.opC0 op d extra
  · exact GroupTwo.opC1 op d extra
  · exact GroupTwo.opD0 op d extra
  · exact GroupTwo.opD1 op d extra
  · exact GroupTwo.opD2 op d extra
  · exact GroupTwo.opD3 op d extra

end Kernel.Proofs.Direct.UserInstr
