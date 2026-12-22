import Kernel.Proofs.UserInstrFloatCompareForms
import Kernel.Proofs.UserInstrVectorMoveDecode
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

def fcForms12 (b : BitVec 8) (sel : Except (Runtime.Error Empty) Int) : Prop :=
  (sel = .ok 1 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 2 ∧ b.extractLsb' 6 2 = 3#2) ∨
  (sel = .ok 3 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 4 ∧ b.extractLsb' 6 2 = 3#2) ∨
  (sel = .ok 5 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 6 ∧ b.extractLsb' 6 2 = 3#2) ∨
  (sel = .ok 7 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 8 ∧ b.extractLsb' 6 2 = 3#2) ∨
  (sel = .ok 9 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 10 ∧ b.extractLsb' 6 2 = 3#2) ∨
  (sel = .ok 11 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 12 ∧ b.extractLsb' 6 2 = 3#2) ∨
  sel = .ok 0

def fcForms4 (b : BitVec 8) (sel : Except (Runtime.Error Empty) Int) : Prop :=
  (sel = .ok 1 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 2 ∧ b.extractLsb' 6 2 = 3#2) ∨
  (sel = .ok 3 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 4 ∧ b.extractLsb' 6 2 = 3#2)

set_option maxHeartbeats 800000 in
omit inst in
theorem fcSelect2C (c : Instruction_Context) (b : BitVec 8) :
    fcForms12 b (Select_Legacy_1_Opcode_2C c true true true b) := by
  unfold fcForms12
  have rep : c.rep_prefix = 243 ∨ c.rep_prefix = 0 ∨ c.rep_prefix = 242 ∨
      (c.rep_prefix ≠ 243 ∧ c.rep_prefix ≠ 0 ∧ c.rep_prefix ≠ 242) := by omega
  rcases rep with r | r | r | ⟨r3,r0,r2⟩
  · by_cases md : b.extractLsb' 6 2 = 3#2 <;> rcases vmBit c.rex_w with hw | hw <;>
      simp [Select_Legacy_1_Opcode_2C,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,md,r,hw]
  · by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
      simp [Select_Legacy_1_Opcode_2C,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,md,r,osz]
  · by_cases md : b.extractLsb' 6 2 = 3#2 <;> rcases vmBit c.rex_w with hw | hw <;>
      simp [Select_Legacy_1_Opcode_2C,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,md,r,hw]
  · have e3 : (c.rep_prefix == 243) = false := beq_eq_false_iff_ne.mpr r3
    have e0 : (c.rep_prefix == 0) = false := beq_eq_false_iff_ne.mpr r0
    have e2 : (c.rep_prefix == 242) = false := beq_eq_false_iff_ne.mpr r2
    simp [Select_Legacy_1_Opcode_2C,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,e3,e0,e2]

set_option maxHeartbeats 800000 in
omit inst in
theorem fcSelect2D (c : Instruction_Context) (b : BitVec 8) :
    fcForms12 b (Select_Legacy_1_Opcode_2D c true true true b) := by
  unfold fcForms12
  have rep : c.rep_prefix = 243 ∨ c.rep_prefix = 0 ∨ c.rep_prefix = 242 ∨
      (c.rep_prefix ≠ 243 ∧ c.rep_prefix ≠ 0 ∧ c.rep_prefix ≠ 242) := by omega
  rcases rep with r | r | r | ⟨r3,r0,r2⟩
  · by_cases md : b.extractLsb' 6 2 = 3#2 <;> rcases vmBit c.rex_w with hw | hw <;>
      simp [Select_Legacy_1_Opcode_2D,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,md,r,hw]
  · by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
      simp [Select_Legacy_1_Opcode_2D,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,md,r,osz]
  · by_cases md : b.extractLsb' 6 2 = 3#2 <;> rcases vmBit c.rex_w with hw | hw <;>
      simp [Select_Legacy_1_Opcode_2D,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,md,r,hw]
  · have e3 : (c.rep_prefix == 243) = false := beq_eq_false_iff_ne.mpr r3
    have e0 : (c.rep_prefix == 0) = false := beq_eq_false_iff_ne.mpr r0
    have e2 : (c.rep_prefix == 242) = false := beq_eq_false_iff_ne.mpr r2
    simp [Select_Legacy_1_Opcode_2D,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,e3,e0,e2]

omit inst in
theorem fcSelect2E (c : Instruction_Context) (b : BitVec 8) :
    fcForms4 b (Select_Legacy_1_Opcode_2E c true true true b) := by
  unfold fcForms4
  by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
    simp [Select_Legacy_1_Opcode_2E,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,md,osz]

omit inst in
theorem fcSelect2F (c : Instruction_Context) (b : BitVec 8) :
    fcForms4 b (Select_Legacy_1_Opcode_2F c true true true b) := by
  unfold fcForms4
  by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
    simp [Select_Legacy_1_Opcode_2F,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,md,osz]

theorem fcMod2C (op : Opcode i s true c ip 0x2C n j keep) (d : DecoderState inst i s) :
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
    rw [decodeLegacy1_run_of_opcode2C _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)]
    apply congrArg some
    unfold Decode_Legacy_1_Opcode_2C
    refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
      (s := afterFetches z j) rfl).trans ?_
    exact specM_bind_run_error _ _ (read z v)

theorem fcMod2D (op : Opcode i s true c ip 0x2D n j keep) (d : DecoderState inst i s) :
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
    rw [decodeLegacy1_run_of_opcode2D _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)]
    apply congrArg some
    unfold Decode_Legacy_1_Opcode_2D
    refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
      (s := afterFetches z j) rfl).trans ?_
    exact specM_bind_run_error _ _ (read z v)

theorem fcMod2E (op : Opcode i s true c ip 0x2E n j keep) (d : DecoderState inst i s) :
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
    rw [decodeLegacy1_run_of_opcode2E _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)]
    apply congrArg some
    unfold Decode_Legacy_1_Opcode_2E
    refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
      (s := afterFetches z j) rfl).trans ?_
    exact specM_bind_run_error _ _ (read z v)

theorem fcMod2F (op : Opcode i s true c ip 0x2F n j keep) (d : DecoderState inst i s) :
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
    rw [decodeLegacy1_run_of_opcode2F _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)]
    apply congrArg some
    unfold Decode_Legacy_1_Opcode_2F
    refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
      (s := afterFetches z j) rfl).trans ?_
    exact specM_bind_run_error _ _ (read z v)

theorem fcDecode2C (op : Opcode i s true c ip 0x2C n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode2C _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_2C
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.sse d
  apply Selected.sse2 d
  have choice := fcSelect2C c b
  unfold fcForms12 at choice
  rcases choice with ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2C_1 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2C_2 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2C_3 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2C_4 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2C_5 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2C_6 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2C_7 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2C_8 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2C_9 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2C_10 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2C_11 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2C_12 op d _ _ _ md)
  · apply Selected.lift sel
    exact gap op "unselected instruction form" (by decide +kernel)

theorem fcDecode2D (op : Opcode i s true c ip 0x2D n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode2D _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_2D
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.sse d
  apply Selected.sse2 d
  have choice := fcSelect2D c b
  unfold fcForms12 at choice
  rcases choice with ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2D_1 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2D_2 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2D_3 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2D_4 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2D_5 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2D_6 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2D_7 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2D_8 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2D_9 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2D_10 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2D_11 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2D_12 op d _ _ _ md)
  · apply Selected.lift sel
    exact gap op "unselected instruction form" (by decide +kernel)

theorem fcDecode2E (op : Opcode i s true c ip 0x2E n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode2E _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_2E
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.sse d
  apply Selected.sse2 d
  have choice := fcSelect2E c b
  unfold fcForms4 at choice
  rcases choice with ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2E_1 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2E_2 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2E_3 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2E_4 op d _ _ _ md)

theorem fcDecode2F (op : Opcode i s true c ip 0x2F n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode2F _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_2F
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.sse d
  apply Selected.sse2 d
  have choice := fcSelect2F c b
  unfold fcForms4 at choice
  rcases choice with ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2F_1 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2F_2 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2F_3 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fc2F_4 op d _ _ _ md)

end FxMove

open FxMove in
theorem Opcode.floatCompare [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (mx : FxState.ValidMXCSR s.MXCSR)
    (hit : x ∈ [0x2c,0x2d,0x2e,0x2f]) :
    PathReplay i s := by
  have _ := mx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl
  · rcases fcMod2C op d with done | ⟨_,_,read⟩
    · exact done
    · exact fcDecode2C op d extra read
  · rcases fcMod2D op d with done | ⟨_,_,read⟩
    · exact done
    · exact fcDecode2D op d extra read
  · rcases fcMod2E op d with done | ⟨_,_,read⟩
    · exact done
    · exact fcDecode2E op d extra read
  · rcases fcMod2F op d with done | ⟨_,_,read⟩
    · exact done
    · exact fcDecode2F op d extra read

end Kernel.Proofs.Direct.UserInstr
