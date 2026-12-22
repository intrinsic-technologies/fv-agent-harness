import Kernel.Proofs.UserInstrFloatConvertForms
import Kernel.Proofs.UserInstrFamilies

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

namespace FxMove

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {x b : BitVec 8} {keep : Bool}

def fcvForms8 (b : BitVec 8) (sel : Except (Runtime.Error Empty) Int) : Prop :=
  (sel = .ok 1 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 2 ∧ b.extractLsb' 6 2 = 3#2) ∨
  (sel = .ok 3 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 4 ∧ b.extractLsb' 6 2 = 3#2) ∨
  (sel = .ok 5 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 6 ∧ b.extractLsb' 6 2 = 3#2) ∨
  (sel = .ok 7 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 8 ∧ b.extractLsb' 6 2 = 3#2) ∨
  sel = .ok 0

def fcvForms6 (b : BitVec 8) (sel : Except (Runtime.Error Empty) Int) : Prop :=
  (sel = .ok 1 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 2 ∧ b.extractLsb' 6 2 = 3#2) ∨
  (sel = .ok 3 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 4 ∧ b.extractLsb' 6 2 = 3#2) ∨
  (sel = .ok 5 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 6 ∧ b.extractLsb' 6 2 = 3#2) ∨
  sel = .ok 0

set_option maxHeartbeats 1600000 in
omit inst in
theorem fcvSelect5A (c : Instruction_Context) (b : BitVec 8) :
    fcvForms8 b (Select_Legacy_1_Opcode_5A c true true b) := by
  unfold fcvForms8
  have rep : c.rep_prefix = 243 ∨ c.rep_prefix = 0 ∨ c.rep_prefix = 242 ∨
      (c.rep_prefix ≠ 243 ∧ c.rep_prefix ≠ 0 ∧ c.rep_prefix ≠ 242) := by omega
  rcases rep with r | r | r | ⟨r3,r0,r2⟩
  · by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
      simp [Select_Legacy_1_Opcode_5A,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,md,r,osz]
  · by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
      simp [Select_Legacy_1_Opcode_5A,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,md,r,osz]
  · by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
      simp [Select_Legacy_1_Opcode_5A,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,md,r,osz]
  · have e3 : (c.rep_prefix == 243) = false := beq_eq_false_iff_ne.mpr r3
    have e0 : (c.rep_prefix == 0) = false := beq_eq_false_iff_ne.mpr r0
    have e2 : (c.rep_prefix == 242) = false := beq_eq_false_iff_ne.mpr r2
    simp [Select_Legacy_1_Opcode_5A,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,e3,e0,e2]

set_option maxHeartbeats 1600000 in
omit inst in
theorem fcvSelect5B (c : Instruction_Context) (b : BitVec 8) :
    fcvForms6 b (Select_Legacy_1_Opcode_5B c true true b) := by
  unfold fcvForms6
  have rep : c.rep_prefix = 243 ∨ c.rep_prefix = 0 ∨ c.rep_prefix = 242 ∨
      (c.rep_prefix ≠ 243 ∧ c.rep_prefix ≠ 0 ∧ c.rep_prefix ≠ 242) := by omega
  rcases rep with r | r | r | ⟨r3,r0,r2⟩
  · by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
      simp [Select_Legacy_1_Opcode_5B,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr,md,r,osz]
  · by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
      simp [Select_Legacy_1_Opcode_5B,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr,md,r,osz]
  · by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
      simp [Select_Legacy_1_Opcode_5B,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr,md,r,osz]
  · have e3 : (c.rep_prefix == 243) = false := beq_eq_false_iff_ne.mpr r3
    have e0 : (c.rep_prefix == 0) = false := beq_eq_false_iff_ne.mpr r0
    have e2 : (c.rep_prefix == 242) = false := beq_eq_false_iff_ne.mpr r2
    simp [Select_Legacy_1_Opcode_5B,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr,e3,e0,e2]

set_option maxHeartbeats 1600000 in
omit inst in
theorem fcvSelectE6 (c : Instruction_Context) (b : BitVec 8) :
    fcvForms6 b (Select_Legacy_1_Opcode_E6 c true true b) := by
  unfold fcvForms6
  have rep : c.rep_prefix = 243 ∨ c.rep_prefix = 0 ∨ c.rep_prefix = 242 ∨
      (c.rep_prefix ≠ 243 ∧ c.rep_prefix ≠ 0 ∧ c.rep_prefix ≠ 242) := by omega
  rcases rep with r | r | r | ⟨r3,r0,r2⟩
  · by_cases md : b.extractLsb' 6 2 = 3#2 <;>
      simp [Select_Legacy_1_Opcode_E6,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,md,r]
  · by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
      simp [Select_Legacy_1_Opcode_E6,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,md,r,osz]
  · by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
      simp [Select_Legacy_1_Opcode_E6,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,md,r,osz]
  · have e3 : (c.rep_prefix == 243) = false := beq_eq_false_iff_ne.mpr r3
    have e0 : (c.rep_prefix == 0) = false := beq_eq_false_iff_ne.mpr r0
    have e2 : (c.rep_prefix == 242) = false := beq_eq_false_iff_ne.mpr r2
    simp [Select_Legacy_1_Opcode_E6,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,e3,e0,e2]

theorem fcvMod5A (op : Opcode i s true c ip 0x5A n j keep) (d : DecoderState inst i s) :
    PathReplay i s ∨ ∃ b k, Fx.ModByte i s ip j k b := by
  obtain ⟨r,k,fault,read⟩ := d.bytes.fetch (n := j) (BitVec.add ip 1#64)
  cases r with
  | ok b => exact .inr ⟨b,k,read⟩
  | error e =>
    obtain ⟨info,rfl,vec⟩ := fault e rfl
    refine .inl (FullReplay.path (.fault d.ready k info (vec.imp_right Or.inl) ?_))
    intro z v
    apply op.error v
    change (Decode_Legacy_1 ip c).run _ = _
    rw [decodeLegacy1_run_of_opcode5A _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)]
    apply congrArg some
    unfold Decode_Legacy_1_Opcode_5A
    refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
      (s := afterFetches z j) rfl).trans ?_
    exact specM_bind_run_error _ _ (read z v)

theorem fcvMod5B (op : Opcode i s true c ip 0x5B n j keep) (d : DecoderState inst i s) :
    PathReplay i s ∨ ∃ b k, Fx.ModByte i s ip j k b := by
  obtain ⟨r,k,fault,read⟩ := d.bytes.fetch (n := j) (BitVec.add ip 1#64)
  cases r with
  | ok b => exact .inr ⟨b,k,read⟩
  | error e =>
    obtain ⟨info,rfl,vec⟩ := fault e rfl
    refine .inl (FullReplay.path (.fault d.ready k info (vec.imp_right Or.inl) ?_))
    intro z v
    apply op.error v
    change (Decode_Legacy_1 ip c).run _ = _
    rw [decodeLegacy1_run_of_opcode5B _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)]
    apply congrArg some
    unfold Decode_Legacy_1_Opcode_5B
    refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
      (s := afterFetches z j) rfl).trans ?_
    exact specM_bind_run_error _ _ (read z v)

theorem fcvModE6 (op : Opcode i s true c ip 0xE6 n j keep) (d : DecoderState inst i s) :
    PathReplay i s ∨ ∃ b k, Fx.ModByte i s ip j k b := by
  obtain ⟨r,k,fault,read⟩ := d.bytes.fetch (n := j) (BitVec.add ip 1#64)
  cases r with
  | ok b => exact .inr ⟨b,k,read⟩
  | error e =>
    obtain ⟨info,rfl,vec⟩ := fault e rfl
    refine .inl (FullReplay.path (.fault d.ready k info (vec.imp_right Or.inl) ?_))
    intro z v
    apply op.error v
    change (Decode_Legacy_1 ip c).run _ = _
    rw [decodeLegacy1_run_of_opcodeE6 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)]
    apply congrArg some
    unfold Decode_Legacy_1_Opcode_E6
    refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
      (s := afterFetches z j) rfl).trans ?_
    exact specM_bind_run_error _ _ (read z v)

theorem fcvDecode5A (op : Opcode i s true c ip 0x5A n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode5A _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_5A
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.sse2 d
  have choice := fcvSelect5A c b
  unfold fcvForms8 at choice
  rcases choice with ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fcv5A_1 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fcv5A_2 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fcv5A_3 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fcv5A_4 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fcv5A_5 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fcv5A_6 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fcv5A_7 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fcv5A_8 op d _ _ _ md)
  · apply Selected.lift sel
    repeat (first | apply Selected.mode d | apply Selected.branch d)
    exact gap op "unselected instruction form" (by decide +kernel)

theorem fcvDecode5B (op : Opcode i s true c ip 0x5B n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode5B _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_5B
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.sse2 d
  have choice := fcvSelect5B c b
  unfold fcvForms6 at choice
  rcases choice with ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fcv5B_1 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fcv5B_2 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fcv5B_3 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fcv5B_4 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fcv5B_5 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fcv5B_6 op d _ _ _ md)
  · apply Selected.lift sel
    repeat (first | apply Selected.mode d | apply Selected.branch d)
    exact gap op "unselected instruction form" (by decide +kernel)

theorem fcvDecodeE6 (op : Opcode i s true c ip 0xE6 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcodeE6 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_E6
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.sse2 d
  have choice := fcvSelectE6 c b
  unfold fcvForms6 at choice
  rcases choice with ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fcvE6_1 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fcvE6_2 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fcvE6_3 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fcvE6_4 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fcvE6_5 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fcvE6_6 op d _ _ _ md)
  · apply Selected.lift sel
    repeat (first | apply Selected.mode d | apply Selected.branch d)
    exact gap op "unselected instruction form" (by decide +kernel)

end FxMove

open FxMove in
theorem Opcode.floatConvert [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (gdt : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (ports : PortBitmap s.external.ram) (mx : FxState.ValidMXCSR s.MXCSR)
    (hit : x ∈ [0x5a,0x5b,0xe6]) : PathReplay i s := by
  have _ := gdt
  have _ := ports
  have _ := mx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl
  · rcases fcvMod5A op d with done | ⟨_,_,read⟩
    · exact done
    · exact fcvDecode5A op d extra read
  · rcases fcvMod5B op d with done | ⟨_,_,read⟩
    · exact done
    · exact fcvDecode5B op d extra read
  · rcases fcvModE6 op d with done | ⟨_,_,read⟩
    · exact done
    · exact fcvDecodeE6 op d extra read

end Kernel.Proofs.Direct.UserInstr
