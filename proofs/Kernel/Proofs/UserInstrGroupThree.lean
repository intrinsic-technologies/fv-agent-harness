import Kernel.Proofs.UserAccessMoves
import Kernel.Proofs.UserInstrOperandState
import Kernel.Proofs.UserInstrGroupThreeForms
import X86Proofs.Step.Decode.Legacy0
import X86Proofs.Step.Decode.Legacy0OpcodeF6
import X86Proofs.Step.Decode.Legacy0OpcodeF7

namespace Kernel.Proofs.Direct.UserInstr.GroupThree
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess BitForm AluDest
open GroupTwo (regCases)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {n j : Nat} {ip : Addr}
  {c : Instruction_Context} {keep : Bool}

theorem opF6 (op : Opcode i s false c ip 0xF6 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  refine formAcc op d (Decode_Legacy_0_Opcode_F6 ip c) ?_ ?_ ?_
  · exact fun z v => decodeLegacy0_run_of_opcodeF6 _ _ _ _ op.legacy.1.1.2.1
      (op.read z v) (d.mode.after v j)
  · intro z t e read
    unfold Decode_Legacy_0_Opcode_F6
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  intro b
  by_cases hm : b.extractLsb' 6 2 = 3#2
  · rcases regCases (b.extractLsb' 3 3) with h | h | h | h | h | h | h | h
    · exact ⟨_,fun _ => Acc.testReg8 d _,fun z t read mode f =>
        decodeLegacy0OpcodeF6_run_of_r0_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Acc.testReg8 d _,fun z t read mode f =>
        decodeLegacy0OpcodeF6_run_of_r1_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Acc.notReg8 d _,fun z t read mode f =>
        decodeLegacy0OpcodeF6_run_of_not_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Acc.negReg8 d _,fun z t read mode f =>
        decodeLegacy0OpcodeF6_run_of_neg_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Acc.mulReg8 d _,fun z t read mode f =>
        decodeLegacy0OpcodeF6_run_of_mul_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Acc.imulReg8 d _,fun z t read mode f =>
        decodeLegacy0OpcodeF6_run_of_imul_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Acc.divReg8 d _,fun z t read mode f =>
        decodeLegacy0OpcodeF6_run_of_div_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Acc.idivReg8 d _,fun z t read mode f =>
        decodeLegacy0OpcodeF6_run_of_idiv_register z t ip c b hm h mode f read⟩
  · rcases regCases (b.extractLsb' 3 3) with h | h | h | h | h | h | h | h
    · exact ⟨_,fun _ => Acc.testMem8 d extra _ _ hm,fun z t read mode f =>
        decodeLegacy0OpcodeF6_run_of_r0_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Acc.testMem8 d extra _ _ hm,fun z t read mode f =>
        decodeLegacy0OpcodeF6_run_of_r1_memory z t ip c b hm h mode f read⟩
    · cases hl : c.lock_prefix_present
      · exact ⟨_,fun _ => Acc.notMem8 d extra _ _ hm,fun z t read mode f =>
          decodeLegacy0OpcodeF6_run_of_not_memory z t ip c b hm h hl mode f read⟩
      · exact ⟨_,fun _ => Acc.notLock8 d extra _ _ hm,fun z t read mode f =>
          decodeLegacy0OpcodeF6_run_of_not_memory_lock z t ip c b hm h hl mode f read⟩
    · cases hl : c.lock_prefix_present
      · exact ⟨_,fun _ => Acc.negMem8 d extra _ _ hm,fun z t read mode f =>
          decodeLegacy0OpcodeF6_run_of_neg_memory z t ip c b hm h hl mode f read⟩
      · exact ⟨_,fun _ => Acc.negLock8 d extra _ _ hm,fun z t read mode f =>
          decodeLegacy0OpcodeF6_run_of_neg_memory_lock z t ip c b hm h hl mode f read⟩
    · exact ⟨_,fun _ => Acc.mulMem8 d extra _ _ hm,fun z t read mode f =>
        decodeLegacy0OpcodeF6_run_of_mul_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Acc.imulMem8 d extra _ _ hm,fun z t read mode f =>
        decodeLegacy0OpcodeF6_run_of_imul_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Acc.divMem8 d extra _ _ hm,fun z t read mode f =>
        decodeLegacy0OpcodeF6_run_of_div_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Acc.idivMem8 d extra _ _ hm,fun z t read mode f =>
        decodeLegacy0OpcodeF6_run_of_idiv_memory z t ip c b hm h mode f read⟩

theorem opF7 (op : Opcode i s false c ip 0xF7 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  refine formAcc op d (Decode_Legacy_0_Opcode_F7 ip c) ?_ ?_ ?_
  · exact fun z v => decodeLegacy0_run_of_opcodeF7 _ _ _ _ op.legacy.1.1.2.1
      (op.read z v) (d.mode.after v j)
  · intro z t e read
    unfold Decode_Legacy_0_Opcode_F7
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  intro b
  by_cases hm : b.extractLsb' 6 2 = 3#2
  · rcases regCases (b.extractLsb' 3 3) with h | h | h | h | h | h | h | h
    · exact ⟨_,fun _ => Acc.testRegV d _,fun z t read mode f =>
        decodeLegacy0OpcodeF7_run_of_r0_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Acc.testRegV d _,fun z t read mode f =>
        decodeLegacy0OpcodeF7_run_of_r1_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Acc.notRegV d _,fun z t read mode f =>
        decodeLegacy0OpcodeF7_run_of_not_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Acc.negRegV d _,fun z t read mode f =>
        decodeLegacy0OpcodeF7_run_of_neg_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Acc.mulRegV d _,fun z t read mode f =>
        decodeLegacy0OpcodeF7_run_of_mul_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Acc.imulRegV d _,fun z t read mode f =>
        decodeLegacy0OpcodeF7_run_of_imul_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Acc.divRegV d _,fun z t read mode f =>
        decodeLegacy0OpcodeF7_run_of_div_register z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Acc.idivRegV d _,fun z t read mode f =>
        decodeLegacy0OpcodeF7_run_of_idiv_register z t ip c b hm h mode f read⟩
  · rcases regCases (b.extractLsb' 3 3) with h | h | h | h | h | h | h | h
    · exact ⟨_,fun _ => Acc.testMemV d extra _ _ hm,fun z t read mode f =>
        decodeLegacy0OpcodeF7_run_of_r0_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Acc.testMemV d extra _ _ hm,fun z t read mode f =>
        decodeLegacy0OpcodeF7_run_of_r1_memory z t ip c b hm h mode f read⟩
    · cases hl : c.lock_prefix_present
      · exact ⟨_,fun _ => Acc.notMemV d extra _ _ hm,fun z t read mode f =>
          decodeLegacy0OpcodeF7_run_of_not_memory z t ip c b hm h hl mode f read⟩
      · exact ⟨_,fun _ => Acc.notLockV d extra _ _ hm,fun z t read mode f =>
          decodeLegacy0OpcodeF7_run_of_not_memory_lock z t ip c b hm h hl mode f read⟩
    · cases hl : c.lock_prefix_present
      · exact ⟨_,fun _ => Acc.negMemV d extra _ _ hm,fun z t read mode f =>
          decodeLegacy0OpcodeF7_run_of_neg_memory z t ip c b hm h hl mode f read⟩
      · exact ⟨_,fun _ => Acc.negLockV d extra _ _ hm,fun z t read mode f =>
          decodeLegacy0OpcodeF7_run_of_neg_memory_lock z t ip c b hm h hl mode f read⟩
    · exact ⟨_,fun _ => Acc.mulMemV d extra _ _ hm,fun z t read mode f =>
        decodeLegacy0OpcodeF7_run_of_mul_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Acc.imulMemV d extra _ _ hm,fun z t read mode f =>
        decodeLegacy0OpcodeF7_run_of_imul_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Acc.divMemV d extra _ _ hm,fun z t read mode f =>
        decodeLegacy0OpcodeF7_run_of_div_memory z t ip c b hm h mode f read⟩
    · exact ⟨_,fun _ => Acc.idivMemV d extra _ _ hm,fun z t read mode f =>
        decodeLegacy0OpcodeF7_run_of_idiv_memory z t ip c b hm h mode f read⟩

end Kernel.Proofs.Direct.UserInstr.GroupThree

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false

theorem Opcode.groupThree [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (hit : x ∈ [0xf6,0xf7]) :
    PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl
  · exact GroupThree.opF6 op d extra
  · exact GroupThree.opF7 op d extra

end Kernel.Proofs.Direct.UserInstr
