import Kernel.Proofs.UserInstrFloatArithmeticForms
import Kernel.Proofs.PrepPciSimdMod

namespace Kernel.Proofs.Direct.UserInstr.FxMove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {x b : BitVec 8} {keep : Bool}

omit inst in
theorem faSelect51 (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) :
    (Select_Legacy_1_Opcode_51 c true sse sse2 b = .ok 1 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_51 c true sse sse2 b = .ok 2 ∧ b.extractLsb' 6 2 = 3#2) ∨
    (Select_Legacy_1_Opcode_51 c true sse sse2 b = .ok 3 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_51 c true sse sse2 b = .ok 4 ∧ b.extractLsb' 6 2 = 3#2) ∨
    (Select_Legacy_1_Opcode_51 c true sse sse2 b = .ok 5 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_51 c true sse sse2 b = .ok 6 ∧ b.extractLsb' 6 2 = 3#2) ∨
    (Select_Legacy_1_Opcode_51 c true sse sse2 b = .ok 7 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_51 c true sse sse2 b = .ok 8 ∧ b.extractLsb' 6 2 = 3#2) ∨
    Select_Legacy_1_Opcode_51 c true sse sse2 b = .ok (-1) ∨
    Select_Legacy_1_Opcode_51 c true sse sse2 b = .ok (-2) ∨
    Select_Legacy_1_Opcode_51 c true sse sse2 b = .ok (-3) ∨
    Select_Legacy_1_Opcode_51 c true sse sse2 b = .ok (-4) ∨
    Select_Legacy_1_Opcode_51 c true sse sse2 b = .ok (-5) ∨
    Select_Legacy_1_Opcode_51 c true sse sse2 b = .ok (-6) ∨
    Select_Legacy_1_Opcode_51 c true sse sse2 b = .ok (-7) ∨
    Select_Legacy_1_Opcode_51 c true sse sse2 b = .ok (-8) ∨
    Select_Legacy_1_Opcode_51 c true sse sse2 b = .ok 0 := by
  by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
    cases sse <;> cases sse2 <;>
    by_cases r0 : c.rep_prefix = 0 <;> by_cases r2 : c.rep_prefix = 242 <;>
    by_cases r3 : c.rep_prefix = 243 <;>
    simp_all [Select_Legacy_1_Opcode_51,x86_runtime,pure,Except.pure,
      HAnd.hAnd,AndOp.and,strictAnd]

theorem faDecode51 (op : Opcode i s true c ip 0x51 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  obtain ⟨sse,sse2,_,cp⟩ := features d k
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode51 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_51
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.step sse (fun z v => (cp z v).1)
  apply Selected.step sse2 (fun z v => (cp z v).2.1)
  rcases faSelect51 c b sse sse2 with ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | sel | sel | sel | sel | sel | sel | sel | sel | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faSqrtPsMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faSqrtPsReg op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faSqrtPdMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faSqrtPdReg op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faSqrtSsMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faSqrtSsReg op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faSqrtSdMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faSqrtSdReg op d _ _ _ md)
  all_goals first
    | (apply Selected.lift sel
       exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE" (by decide +kernel)))
    | (apply Selected.lift sel
       exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE2" (by decide +kernel)))
    | (apply Selected.lift sel
       exact gap op "unselected instruction form" (by decide +kernel))

omit inst in
theorem faSelect58 (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) :
    (Select_Legacy_1_Opcode_58 c true sse sse2 b = .ok 1 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_58 c true sse sse2 b = .ok 2 ∧ b.extractLsb' 6 2 = 3#2) ∨
    (Select_Legacy_1_Opcode_58 c true sse sse2 b = .ok 3 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_58 c true sse sse2 b = .ok 4 ∧ b.extractLsb' 6 2 = 3#2) ∨
    (Select_Legacy_1_Opcode_58 c true sse sse2 b = .ok 5 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_58 c true sse sse2 b = .ok 6 ∧ b.extractLsb' 6 2 = 3#2) ∨
    (Select_Legacy_1_Opcode_58 c true sse sse2 b = .ok 7 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_58 c true sse sse2 b = .ok 8 ∧ b.extractLsb' 6 2 = 3#2) ∨
    Select_Legacy_1_Opcode_58 c true sse sse2 b = .ok (-1) ∨
    Select_Legacy_1_Opcode_58 c true sse sse2 b = .ok (-2) ∨
    Select_Legacy_1_Opcode_58 c true sse sse2 b = .ok (-3) ∨
    Select_Legacy_1_Opcode_58 c true sse sse2 b = .ok (-4) ∨
    Select_Legacy_1_Opcode_58 c true sse sse2 b = .ok (-5) ∨
    Select_Legacy_1_Opcode_58 c true sse sse2 b = .ok (-6) ∨
    Select_Legacy_1_Opcode_58 c true sse sse2 b = .ok (-7) ∨
    Select_Legacy_1_Opcode_58 c true sse sse2 b = .ok (-8) ∨
    Select_Legacy_1_Opcode_58 c true sse sse2 b = .ok 0 := by
  by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
    cases sse <;> cases sse2 <;>
    by_cases r0 : c.rep_prefix = 0 <;> by_cases r2 : c.rep_prefix = 242 <;>
    by_cases r3 : c.rep_prefix = 243 <;>
    simp_all [Select_Legacy_1_Opcode_58,x86_runtime,pure,Except.pure,
      HAnd.hAnd,AndOp.and,strictAnd]

theorem faDecode58 (op : Opcode i s true c ip 0x58 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  obtain ⟨sse,sse2,_,cp⟩ := features d k
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode58 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_58
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.step sse (fun z v => (cp z v).1)
  apply Selected.step sse2 (fun z v => (cp z v).2.1)
  rcases faSelect58 c b sse sse2 with ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | sel | sel | sel | sel | sel | sel | sel | sel | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faAddPdMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faAddPdReg op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faAddPsMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faAddPsReg op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faAddSdMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faAddSdReg op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faAddSsMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faAddSsReg op d _ _ _ md)
  all_goals first
    | (apply Selected.lift sel
       exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE" (by decide +kernel)))
    | (apply Selected.lift sel
       exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE2" (by decide +kernel)))
    | (apply Selected.lift sel
       exact gap op "unselected instruction form" (by decide +kernel))

omit inst in
theorem faSelect59 (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) :
    (Select_Legacy_1_Opcode_59 c true sse sse2 b = .ok 1 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_59 c true sse sse2 b = .ok 2 ∧ b.extractLsb' 6 2 = 3#2) ∨
    (Select_Legacy_1_Opcode_59 c true sse sse2 b = .ok 3 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_59 c true sse sse2 b = .ok 4 ∧ b.extractLsb' 6 2 = 3#2) ∨
    (Select_Legacy_1_Opcode_59 c true sse sse2 b = .ok 5 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_59 c true sse sse2 b = .ok 6 ∧ b.extractLsb' 6 2 = 3#2) ∨
    (Select_Legacy_1_Opcode_59 c true sse sse2 b = .ok 7 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_59 c true sse sse2 b = .ok 8 ∧ b.extractLsb' 6 2 = 3#2) ∨
    Select_Legacy_1_Opcode_59 c true sse sse2 b = .ok (-1) ∨
    Select_Legacy_1_Opcode_59 c true sse sse2 b = .ok (-2) ∨
    Select_Legacy_1_Opcode_59 c true sse sse2 b = .ok (-3) ∨
    Select_Legacy_1_Opcode_59 c true sse sse2 b = .ok (-4) ∨
    Select_Legacy_1_Opcode_59 c true sse sse2 b = .ok (-5) ∨
    Select_Legacy_1_Opcode_59 c true sse sse2 b = .ok (-6) ∨
    Select_Legacy_1_Opcode_59 c true sse sse2 b = .ok (-7) ∨
    Select_Legacy_1_Opcode_59 c true sse sse2 b = .ok (-8) ∨
    Select_Legacy_1_Opcode_59 c true sse sse2 b = .ok 0 := by
  by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
    cases sse <;> cases sse2 <;>
    by_cases r0 : c.rep_prefix = 0 <;> by_cases r2 : c.rep_prefix = 242 <;>
    by_cases r3 : c.rep_prefix = 243 <;>
    simp_all [Select_Legacy_1_Opcode_59,x86_runtime,pure,Except.pure,
      HAnd.hAnd,AndOp.and,strictAnd]

theorem faDecode59 (op : Opcode i s true c ip 0x59 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  obtain ⟨sse,sse2,_,cp⟩ := features d k
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode59 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_59
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.step sse (fun z v => (cp z v).1)
  apply Selected.step sse2 (fun z v => (cp z v).2.1)
  rcases faSelect59 c b sse sse2 with ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | sel | sel | sel | sel | sel | sel | sel | sel | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faMulPdMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faMulPdReg op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faMulPsMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faMulPsReg op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faMulSdMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faMulSdReg op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faMulSsMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faMulSsReg op d _ _ _ md)
  all_goals first
    | (apply Selected.lift sel
       exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE" (by decide +kernel)))
    | (apply Selected.lift sel
       exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE2" (by decide +kernel)))
    | (apply Selected.lift sel
       exact gap op "unselected instruction form" (by decide +kernel))

omit inst in
theorem faSelect5C (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) :
    (Select_Legacy_1_Opcode_5C c true sse sse2 b = .ok 1 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_5C c true sse sse2 b = .ok 2 ∧ b.extractLsb' 6 2 = 3#2) ∨
    (Select_Legacy_1_Opcode_5C c true sse sse2 b = .ok 3 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_5C c true sse sse2 b = .ok 4 ∧ b.extractLsb' 6 2 = 3#2) ∨
    (Select_Legacy_1_Opcode_5C c true sse sse2 b = .ok 5 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_5C c true sse sse2 b = .ok 6 ∧ b.extractLsb' 6 2 = 3#2) ∨
    (Select_Legacy_1_Opcode_5C c true sse sse2 b = .ok 7 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_5C c true sse sse2 b = .ok 8 ∧ b.extractLsb' 6 2 = 3#2) ∨
    Select_Legacy_1_Opcode_5C c true sse sse2 b = .ok (-1) ∨
    Select_Legacy_1_Opcode_5C c true sse sse2 b = .ok (-2) ∨
    Select_Legacy_1_Opcode_5C c true sse sse2 b = .ok (-3) ∨
    Select_Legacy_1_Opcode_5C c true sse sse2 b = .ok (-4) ∨
    Select_Legacy_1_Opcode_5C c true sse sse2 b = .ok (-5) ∨
    Select_Legacy_1_Opcode_5C c true sse sse2 b = .ok (-6) ∨
    Select_Legacy_1_Opcode_5C c true sse sse2 b = .ok (-7) ∨
    Select_Legacy_1_Opcode_5C c true sse sse2 b = .ok (-8) ∨
    Select_Legacy_1_Opcode_5C c true sse sse2 b = .ok 0 := by
  by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
    cases sse <;> cases sse2 <;>
    by_cases r0 : c.rep_prefix = 0 <;> by_cases r2 : c.rep_prefix = 242 <;>
    by_cases r3 : c.rep_prefix = 243 <;>
    simp_all [Select_Legacy_1_Opcode_5C,x86_runtime,pure,Except.pure,
      HAnd.hAnd,AndOp.and,strictAnd]

theorem faDecode5C (op : Opcode i s true c ip 0x5c n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  obtain ⟨sse,sse2,_,cp⟩ := features d k
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode5C _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_5C
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.step sse (fun z v => (cp z v).1)
  apply Selected.step sse2 (fun z v => (cp z v).2.1)
  rcases faSelect5C c b sse sse2 with ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | sel | sel | sel | sel | sel | sel | sel | sel | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faSubSdMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faSubSdReg op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faSubSsMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faSubSsReg op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faSubPdMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faSubPdReg op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faSubPsMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faSubPsReg op d _ _ _ md)
  all_goals first
    | (apply Selected.lift sel
       exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE" (by decide +kernel)))
    | (apply Selected.lift sel
       exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE2" (by decide +kernel)))
    | (apply Selected.lift sel
       exact gap op "unselected instruction form" (by decide +kernel))

omit inst in
theorem faSelect5E (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) :
    (Select_Legacy_1_Opcode_5E c true sse sse2 b = .ok 1 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_5E c true sse sse2 b = .ok 2 ∧ b.extractLsb' 6 2 = 3#2) ∨
    (Select_Legacy_1_Opcode_5E c true sse sse2 b = .ok 3 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_5E c true sse sse2 b = .ok 4 ∧ b.extractLsb' 6 2 = 3#2) ∨
    (Select_Legacy_1_Opcode_5E c true sse sse2 b = .ok 5 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_5E c true sse sse2 b = .ok 6 ∧ b.extractLsb' 6 2 = 3#2) ∨
    (Select_Legacy_1_Opcode_5E c true sse sse2 b = .ok 7 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_5E c true sse sse2 b = .ok 8 ∧ b.extractLsb' 6 2 = 3#2) ∨
    Select_Legacy_1_Opcode_5E c true sse sse2 b = .ok (-1) ∨
    Select_Legacy_1_Opcode_5E c true sse sse2 b = .ok (-2) ∨
    Select_Legacy_1_Opcode_5E c true sse sse2 b = .ok (-3) ∨
    Select_Legacy_1_Opcode_5E c true sse sse2 b = .ok (-4) ∨
    Select_Legacy_1_Opcode_5E c true sse sse2 b = .ok (-5) ∨
    Select_Legacy_1_Opcode_5E c true sse sse2 b = .ok (-6) ∨
    Select_Legacy_1_Opcode_5E c true sse sse2 b = .ok (-7) ∨
    Select_Legacy_1_Opcode_5E c true sse sse2 b = .ok (-8) ∨
    Select_Legacy_1_Opcode_5E c true sse sse2 b = .ok 0 := by
  by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
    cases sse <;> cases sse2 <;>
    by_cases r0 : c.rep_prefix = 0 <;> by_cases r2 : c.rep_prefix = 242 <;>
    by_cases r3 : c.rep_prefix = 243 <;>
    simp_all [Select_Legacy_1_Opcode_5E,x86_runtime,pure,Except.pure,
      HAnd.hAnd,AndOp.and,strictAnd]

theorem faDecode5E (op : Opcode i s true c ip 0x5e n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  obtain ⟨sse,sse2,_,cp⟩ := features d k
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode5E _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_5E
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.step sse (fun z v => (cp z v).1)
  apply Selected.step sse2 (fun z v => (cp z v).2.1)
  rcases faSelect5E c b sse sse2 with ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | sel | sel | sel | sel | sel | sel | sel | sel | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faDivPdMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faDivPdReg op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faDivPsMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faDivPsReg op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faDivSdMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faDivSdReg op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faDivSsMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faDivSsReg op d _ _ _ md)
  all_goals first
    | (apply Selected.lift sel
       exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE" (by decide +kernel)))
    | (apply Selected.lift sel
       exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE2" (by decide +kernel)))
    | (apply Selected.lift sel
       exact gap op "unselected instruction form" (by decide +kernel))

end Kernel.Proofs.Direct.UserInstr.FxMove

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false

theorem Opcode.floatArithmeticBasic [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (hit : x ∈ [0x51,0x58,0x59,0x5c,0x5e]) : PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl
  · rcases op.floatMod d (by decide) with done | ⟨_,_,read⟩
    · exact done
    · exact FxMove.faDecode51 op d extra read
  · rcases op.floatMod d (by decide) with done | ⟨_,_,read⟩
    · exact done
    · exact FxMove.faDecode58 op d extra read
  · rcases op.floatMod d (by decide) with done | ⟨_,_,read⟩
    · exact done
    · exact FxMove.faDecode59 op d extra read
  · rcases op.floatMod d (by decide) with done | ⟨_,_,read⟩
    · exact done
    · exact FxMove.faDecode5C op d extra read
  · rcases op.floatMod d (by decide) with done | ⟨_,_,read⟩
    · exact done
    · exact FxMove.faDecode5E op d extra read

end Kernel.Proofs.Direct.UserInstr
