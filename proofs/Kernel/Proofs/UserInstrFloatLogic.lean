import Kernel.Proofs.UserInstrFloatLogicForms
import Kernel.Proofs.PrepPciSimdMod

namespace Kernel.Proofs.Direct.UserInstr.FxMove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {x b : BitVec 8} {keep : Bool}

omit inst in
theorem logicSelect54 (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) :
    (Select_Legacy_1_Opcode_54 c true sse sse2 b = .ok 1 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_54 c true sse sse2 b = .ok 2 ∧ b.extractLsb' 6 2 = 3#2) ∨
    (Select_Legacy_1_Opcode_54 c true sse sse2 b = .ok 3 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_54 c true sse sse2 b = .ok 4 ∧ b.extractLsb' 6 2 = 3#2) ∨
    Select_Legacy_1_Opcode_54 c true sse sse2 b = .ok (-1) ∨
    Select_Legacy_1_Opcode_54 c true sse sse2 b = .ok (-2) ∨
    Select_Legacy_1_Opcode_54 c true sse sse2 b = .ok (-3) ∨
    Select_Legacy_1_Opcode_54 c true sse sse2 b = .ok (-4) := by
  by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
    cases sse <;> cases sse2 <;>
    simp [Select_Legacy_1_Opcode_54,x86_runtime,pure,Except.pure,md,osz,
      HAnd.hAnd,AndOp.and,strictAnd]

omit inst in
theorem logicSelect55 (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) :
    (Select_Legacy_1_Opcode_55 c true sse sse2 b = .ok 1 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_55 c true sse sse2 b = .ok 2 ∧ b.extractLsb' 6 2 = 3#2) ∨
    (Select_Legacy_1_Opcode_55 c true sse sse2 b = .ok 3 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_55 c true sse sse2 b = .ok 4 ∧ b.extractLsb' 6 2 = 3#2) ∨
    Select_Legacy_1_Opcode_55 c true sse sse2 b = .ok (-1) ∨
    Select_Legacy_1_Opcode_55 c true sse sse2 b = .ok (-2) ∨
    Select_Legacy_1_Opcode_55 c true sse sse2 b = .ok (-3) ∨
    Select_Legacy_1_Opcode_55 c true sse sse2 b = .ok (-4) := by
  by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
    cases sse <;> cases sse2 <;>
    simp [Select_Legacy_1_Opcode_55,x86_runtime,pure,Except.pure,md,osz,
      HAnd.hAnd,AndOp.and,strictAnd]

omit inst in
theorem logicSelect56 (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) :
    (Select_Legacy_1_Opcode_56 c true sse sse2 b = .ok 1 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_56 c true sse sse2 b = .ok 2 ∧ b.extractLsb' 6 2 = 3#2) ∨
    (Select_Legacy_1_Opcode_56 c true sse sse2 b = .ok 3 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_56 c true sse sse2 b = .ok 4 ∧ b.extractLsb' 6 2 = 3#2) ∨
    Select_Legacy_1_Opcode_56 c true sse sse2 b = .ok (-1) ∨
    Select_Legacy_1_Opcode_56 c true sse sse2 b = .ok (-2) ∨
    Select_Legacy_1_Opcode_56 c true sse sse2 b = .ok (-3) ∨
    Select_Legacy_1_Opcode_56 c true sse sse2 b = .ok (-4) := by
  by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
    cases sse <;> cases sse2 <;>
    simp [Select_Legacy_1_Opcode_56,x86_runtime,pure,Except.pure,md,osz,
      HAnd.hAnd,AndOp.and,strictAnd]

omit inst in
theorem logicSelect57 (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) :
    (Select_Legacy_1_Opcode_57 c true sse sse2 b = .ok 1 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_57 c true sse sse2 b = .ok 2 ∧ b.extractLsb' 6 2 = 3#2) ∨
    (Select_Legacy_1_Opcode_57 c true sse sse2 b = .ok 3 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_57 c true sse sse2 b = .ok 4 ∧ b.extractLsb' 6 2 = 3#2) ∨
    Select_Legacy_1_Opcode_57 c true sse sse2 b = .ok (-1) ∨
    Select_Legacy_1_Opcode_57 c true sse sse2 b = .ok (-2) ∨
    Select_Legacy_1_Opcode_57 c true sse sse2 b = .ok (-3) ∨
    Select_Legacy_1_Opcode_57 c true sse sse2 b = .ok (-4) := by
  by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
    cases sse <;> cases sse2 <;>
    simp [Select_Legacy_1_Opcode_57,x86_runtime,pure,Except.pure,md,osz,
      HAnd.hAnd,AndOp.and,strictAnd]

theorem logicDecode54 (op : Opcode i s true c ip 0x54 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  obtain ⟨sse,sse2,_,cp⟩ := features d k
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode54 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_54
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.step sse (fun z v => (cp z v).1)
  apply Selected.step sse2 (fun z v => (cp z v).2.1)
  rcases logicSelect54 c b sse sse2 with ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ |
      sel | sel | sel | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (logicAndPsMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (logicAndPsReg op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (logicAndPdMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (logicAndPdReg op d _ _ _ md)
  all_goals first
    | (apply Selected.lift sel
       exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE" (by decide +kernel)))
    | (apply Selected.lift sel
       exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE2" (by decide +kernel)))

theorem logicDecode55 (op : Opcode i s true c ip 0x55 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  obtain ⟨sse,sse2,_,cp⟩ := features d k
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode55 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_55
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.step sse (fun z v => (cp z v).1)
  apply Selected.step sse2 (fun z v => (cp z v).2.1)
  rcases logicSelect55 c b sse sse2 with ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ |
      sel | sel | sel | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (logicAndnPsMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (logicAndnPsReg op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (logicAndnPdMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (logicAndnPdReg op d _ _ _ md)
  all_goals first
    | (apply Selected.lift sel
       exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE" (by decide +kernel)))
    | (apply Selected.lift sel
       exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE2" (by decide +kernel)))

theorem logicDecode56 (op : Opcode i s true c ip 0x56 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  obtain ⟨sse,sse2,_,cp⟩ := features d k
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode56 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_56
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.step sse (fun z v => (cp z v).1)
  apply Selected.step sse2 (fun z v => (cp z v).2.1)
  rcases logicSelect56 c b sse sse2 with ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ |
      sel | sel | sel | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (logicOrPsMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (logicOrPsReg op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (logicOrPdMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (logicOrPdReg op d _ _ _ md)
  all_goals first
    | (apply Selected.lift sel
       exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE" (by decide +kernel)))
    | (apply Selected.lift sel
       exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE2" (by decide +kernel)))

theorem logicDecode57 (op : Opcode i s true c ip 0x57 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  obtain ⟨sse,sse2,_,cp⟩ := features d k
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode57 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_57
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.step sse (fun z v => (cp z v).1)
  apply Selected.step sse2 (fun z v => (cp z v).2.1)
  rcases logicSelect57 c b sse sse2 with ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ |
      sel | sel | sel | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (logicXorPsMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (logicXorPsReg op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (logicXorPdMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (logicXorPdReg op d _ _ _ md)
  all_goals first
    | (apply Selected.lift sel
       exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE" (by decide +kernel)))
    | (apply Selected.lift sel
       exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE2" (by decide +kernel)))

end Kernel.Proofs.Direct.UserInstr.FxMove

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false

theorem Opcode.floatLogic [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (hit : x ∈ [0x54,0x55,0x56,0x57]) :
    PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl
  · rcases op.floatMod d (by decide) with done | ⟨_,_,read⟩
    · exact done
    · exact FxMove.logicDecode54 op d extra read
  · rcases op.floatMod d (by decide) with done | ⟨_,_,read⟩
    · exact done
    · exact FxMove.logicDecode55 op d extra read
  · rcases op.floatMod d (by decide) with done | ⟨_,_,read⟩
    · exact done
    · exact FxMove.logicDecode56 op d extra read
  · rcases op.floatMod d (by decide) with done | ⟨_,_,read⟩
    · exact done
    · exact FxMove.logicDecode57 op d extra read

end Kernel.Proofs.Direct.UserInstr
