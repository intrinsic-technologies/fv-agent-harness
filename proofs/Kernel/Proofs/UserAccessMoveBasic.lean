import Kernel.Proofs.UserAccessMoveSelect
import X86Proofs.Step.Decode.Legacy0Opcode86
import X86Proofs.Step.Decode.Legacy0Opcode87
import X86Proofs.Step.Decode.Legacy0Opcode88
import X86Proofs.Step.Decode.Legacy0Opcode89
import X86Proofs.Step.Decode.Legacy0Opcode8A
import X86Proofs.Step.Decode.Legacy0Opcode8B
import X86Proofs.Step.Decode.Legacy1OpcodeB6
import X86Proofs.Step.Decode.Legacy1OpcodeBE
import X86Proofs.Instructions.Lea.Decode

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

theorem Opcode.move86 (op : Opcode i s false c ip 0x86 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : PathReplay i s := by
  refine op.moveRM d (Decode_Legacy_0_Opcode_86 ip c) ?_ ?_ ?_
  · exact fun z v => decodeLegacy0_run_of_opcode86 _ _ _ _ op.legacy.1.1.2.1
      (op.read z v) (d.mode.after v j)
  · intro z t e read
    unfold Decode_Legacy_0_Opcode_86
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  intro b
  by_cases hm : b.extractLsb' 6 2 = 3#2
  · refine ⟨_,.inl (fun k => MoveStep.reg86 (n := k) (c := c) d
        (Canonical.next (op.low d) (k := 2) (by decide)) (b.extractLsb' 3 3) (b.extractLsb' 0 3)),?_⟩
    intro z t read mode f
    exact decodeLegacy0Opcode86_run_of_register z t ip c b hm mode f read
  refine ⟨_,.inl (fun k => MoveStep.mem86 (n := k) (ip := BitVec.add ip 2#64) d extra op.legacy
    (fun _ => Canonical.afterModRM (op.low d)) _ (b.extractLsb' 3 3) (b.extractLsb' 0 3) hm),?_⟩
  intro z t read mode f
  cases lock : c.lock_prefix_present
  · exact decodeLegacy0Opcode86_run_of_memory z t ip c b hm lock mode f read
  · exact decodeLegacy0Opcode86_run_of_memory_lock z t ip c b hm lock mode f read

theorem Opcode.move87 (op : Opcode i s false c ip 0x87 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : PathReplay i s := by
  refine op.moveRM d (Decode_Legacy_0_Opcode_87 ip c) ?_ ?_ ?_
  · exact fun z v => decodeLegacy0_run_of_opcode87 _ _ _ _ op.legacy.1.1.2.1
      (op.read z v) (d.mode.after v j)
  · intro z t e read
    unfold Decode_Legacy_0_Opcode_87
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  intro b
  by_cases hm : b.extractLsb' 6 2 = 3#2
  · refine ⟨_,.inl (fun k => MoveStep.reg87 (n := k) (c := c) d op.legacy
        (Canonical.next (op.low d) (k := 2) (by decide)) (b.extractLsb' 3 3) (b.extractLsb' 0 3)),?_⟩
    intro z t read mode f
    exact decodeLegacy0Opcode87_run_of_register z t ip c b hm mode f read
  refine ⟨_,.inl (fun k => MoveStep.mem87 (n := k) (ip := BitVec.add ip 2#64) d extra op.legacy
    (fun _ => Canonical.afterModRM (op.low d)) _ (b.extractLsb' 3 3) (b.extractLsb' 0 3) hm),?_⟩
  intro z t read mode f
  cases lock : c.lock_prefix_present
  · exact decodeLegacy0Opcode87_run_of_memory z t ip c b hm lock mode f read
  · exact decodeLegacy0Opcode87_run_of_memory_lock z t ip c b hm lock mode f read

theorem Opcode.move88 (op : Opcode i s false c ip 0x88 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : PathReplay i s := by
  refine op.moveRM d (Decode_Legacy_0_Opcode_88 ip c) ?_ ?_ ?_
  · exact fun z v => decodeLegacy0_run_of_opcode88 _ _ _ _ op.legacy.1.1.2.1
      (op.read z v) (d.mode.after v j)
  · intro z t e read
    unfold Decode_Legacy_0_Opcode_88
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  intro b
  by_cases hm : b.extractLsb' 6 2 = 3#2
  · refine ⟨_,.inl (fun k => MoveStep.reg88 (n := k) (c := c) d
        (Canonical.next (op.low d) (k := 2) (by decide)) (b.extractLsb' 3 3) (b.extractLsb' 0 3)),?_⟩
    intro z t read mode f
    exact decodeLegacy0Opcode88_run_of_register z t ip c b hm mode f read
  refine ⟨_,.inl (fun k => MoveStep.mem88 (n := k) (ip := BitVec.add ip 2#64) d extra op.legacy
    (fun _ => Canonical.afterModRM (op.low d)) _ (b.extractLsb' 3 3) (b.extractLsb' 0 3) hm),?_⟩
  intro z t read mode f
  exact decodeLegacy0Opcode88_run_of_memory z t ip c b hm mode f read

theorem Opcode.move89 (op : Opcode i s false c ip 0x89 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : PathReplay i s := by
  refine op.moveRM d (Decode_Legacy_0_Opcode_89 ip c) ?_ ?_ ?_
  · exact fun z v => decodeLegacy0_run_of_opcode89 _ _ _ _ op.legacy.1.1.2.1
      (op.read z v) (d.mode.after v j)
  · intro z t e read
    unfold Decode_Legacy_0_Opcode_89
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  intro b
  by_cases hm : b.extractLsb' 6 2 = 3#2
  · refine ⟨_,.inl (fun k => MoveStep.reg89 (n := k) (c := c) d op.legacy
        (Canonical.next (op.low d) (k := 2) (by decide)) (b.extractLsb' 3 3) (b.extractLsb' 0 3)),?_⟩
    intro z t read mode f
    exact decodeLegacy0Opcode89_run_of_register z t ip c b hm mode f read
  refine ⟨_,.inl (fun k => MoveStep.mem89 (n := k) (ip := BitVec.add ip 2#64) d extra op.legacy
    (fun _ => Canonical.afterModRM (op.low d)) _ (b.extractLsb' 3 3) (b.extractLsb' 0 3) hm),?_⟩
  intro z t read mode f
  exact decodeLegacy0Opcode89_run_of_memory z t ip c b hm mode f read

theorem Opcode.move8A (op : Opcode i s false c ip 0x8A n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : PathReplay i s := by
  refine op.moveRM d (Decode_Legacy_0_Opcode_8A ip c) ?_ ?_ ?_
  · exact fun z v => decodeLegacy0_run_of_opcode8A _ _ _ _ op.legacy.1.1.2.1
      (op.read z v) (d.mode.after v j)
  · intro z t e read
    unfold Decode_Legacy_0_Opcode_8A
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  intro b
  by_cases hm : b.extractLsb' 6 2 = 3#2
  · refine ⟨_,.inl (fun k => MoveStep.reg8A (n := k) (c := c) d
        (Canonical.next (op.low d) (k := 2) (by decide)) (b.extractLsb' 3 3) (b.extractLsb' 0 3)),?_⟩
    intro z t read mode f
    exact decodeLegacy0Opcode8A_run_of_register z t ip c b hm mode f read
  refine ⟨_,.inl (fun k => MoveStep.mem8A (n := k) (ip := BitVec.add ip 2#64) d extra op.legacy
    (fun _ => Canonical.afterModRM (op.low d)) _ (b.extractLsb' 3 3) (b.extractLsb' 0 3) hm),?_⟩
  intro z t read mode f
  exact decodeLegacy0Opcode8A_run_of_memory z t ip c b hm mode f read

theorem Opcode.move8B (op : Opcode i s false c ip 0x8B n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : PathReplay i s := by
  refine op.moveRM d (Decode_Legacy_0_Opcode_8B ip c) ?_ ?_ ?_
  · exact fun z v => decodeLegacy0_run_of_opcode8B _ _ _ _ op.legacy.1.1.2.1
      (op.read z v) (d.mode.after v j)
  · intro z t e read
    unfold Decode_Legacy_0_Opcode_8B
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  intro b
  by_cases hm : b.extractLsb' 6 2 = 3#2
  · refine ⟨_,.inl (fun k => MoveStep.reg8B (n := k) (c := c) d op.legacy
        (Canonical.next (op.low d) (k := 2) (by decide)) (b.extractLsb' 3 3) (b.extractLsb' 0 3)),?_⟩
    intro z t read mode f
    exact decodeLegacy0Opcode8B_run_of_register z t ip c b hm mode f read
  refine ⟨_,.inl (fun k => MoveStep.mem8B (n := k) (ip := BitVec.add ip 2#64) d extra op.legacy
    (fun _ => Canonical.afterModRM (op.low d)) _ (b.extractLsb' 3 3) (b.extractLsb' 0 3) hm),?_⟩
  intro z t read mode f
  exact decodeLegacy0Opcode8B_run_of_memory z t ip c b hm mode f read

theorem Opcode.moveB6 (op : Opcode i s true c ip 0xB6 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : PathReplay i s := by
  refine op.moveRM d (Decode_Legacy_1_Opcode_B6 ip c) ?_ ?_ ?_
  · exact fun z v => decodeLegacy1_run_of_opcodeB6 _ _ _ _ op.legacy.1.1.2.1
      (d.mode.after v j) (op.read z v)
  · intro z t e read
    unfold Decode_Legacy_1_Opcode_B6
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  intro b
  by_cases hm : b.extractLsb' 6 2 = 3#2
  · refine ⟨_,.inl (fun k => MoveStep.regB6 (n := k) (c := c) d op.legacy
        (Canonical.next (op.low d) (k := 2) (by decide)) (b.extractLsb' 3 3) (b.extractLsb' 0 3)),?_⟩
    intro z t read mode f
    exact decodeLegacy1OpcodeB6_run_of_register z t ip c b hm mode f read
  refine ⟨_,.inl (fun k => MoveStep.memB6 (n := k) (ip := BitVec.add ip 2#64) d extra op.legacy
    (fun _ => Canonical.afterModRM (op.low d)) _ (b.extractLsb' 3 3) (b.extractLsb' 0 3) hm),?_⟩
  intro z t read mode f
  exact decodeLegacy1OpcodeB6_run_of_memory z t ip c b hm mode f read

theorem Opcode.moveBE (op : Opcode i s true c ip 0xBE n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : PathReplay i s := by
  refine op.moveRM d (Decode_Legacy_1_Opcode_BE ip c) ?_ ?_ ?_
  · exact fun z v => decodeLegacy1_run_of_opcodeBE _ _ _ _ op.legacy.1.1.2.1
      (d.mode.after v j) (op.read z v)
  · intro z t e read
    unfold Decode_Legacy_1_Opcode_BE
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  intro b
  by_cases hm : b.extractLsb' 6 2 = 3#2
  · refine ⟨_,.inl (fun k => MoveStep.regBE (n := k) (c := c) d op.legacy
        (Canonical.next (op.low d) (k := 2) (by decide)) (b.extractLsb' 3 3) (b.extractLsb' 0 3)),?_⟩
    intro z t read mode f
    exact decodeLegacy1OpcodeBE_run_of_register z t ip c b hm mode f read
  refine ⟨_,.inl (fun k => MoveStep.memBE (n := k) (ip := BitVec.add ip 2#64) d extra op.legacy
    (fun _ => Canonical.afterModRM (op.low d)) _ (b.extractLsb' 3 3) (b.extractLsb' 0 3) hm),?_⟩
  intro z t read mode f
  exact decodeLegacy1OpcodeBE_run_of_memory z t ip c b hm mode f read

theorem Opcode.move8D (op : Opcode i s false c ip 0x8D n j keep)
    (d : DecoderState inst i s) : PathReplay i s := by
  refine op.moveRM d (Decode_Legacy_0_Opcode_8D ip c) ?_ ?_ ?_
  · exact fun z v => decodeLegacy0_run_of_opcode8D _ _ _ _ op.legacy.1.1.2.1
      (op.read z v) (d.mode.after v j)
  · intro z t e read
    unfold Decode_Legacy_0_Opcode_8D
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  intro b
  by_cases hm : b.extractLsb' 6 2 = 3#2
  · refine MoveSelection.invalid ?_
    intro z t read mode _
    have sel : Select_Legacy_0_Opcode_8D c true b = .ok 0 := by
      simp [Select_Legacy_0_Opcode_8D,x86_runtime,pure,Except.pure,hm,HAnd.hAnd,AndOp.and,strictAnd]
    unfold Decode_Legacy_0_Opcode_8D
    spec_bind_rfl
    spec_bind_with read
    spec_bind_with mode
    spec_bind_with (liftM_run_of_ok sel t)
    simp only [Int.reduceBEq,Bool.false_eq_true,↓reduceIte,x86_runtime,hm]
    spec_run [In_64Bit_Mode => mode]
  refine ⟨_,.inl (fun k => MoveStep.lea (n := k) (ip := BitVec.add ip 2#64) d op.legacy
    (fun _ => Canonical.afterModRM (op.low d)) _ (b.extractLsb' 3 3) (b.extractLsb' 0 3) hm),?_⟩
  intro z t read mode f
  exact decodeLegacy0Opcode8D_run_of_memory z t ip c b hm mode f read

end Kernel.Proofs.Direct.UserInstr
