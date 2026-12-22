import Kernel.Proofs.UserInstrFloatSelectForms
import Kernel.Proofs.PrepPciSimdMod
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

def fsForms8 (b : BitVec 8) (sel : Except (Runtime.Error Empty) Int) : Prop :=
  (sel = .ok 1 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 2 ∧ b.extractLsb' 6 2 = 3#2) ∨
  (sel = .ok 3 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 4 ∧ b.extractLsb' 6 2 = 3#2) ∨
  (sel = .ok 5 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 6 ∧ b.extractLsb' 6 2 = 3#2) ∨
  (sel = .ok 7 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 8 ∧ b.extractLsb' 6 2 = 3#2) ∨
  sel = .ok 0

set_option maxHeartbeats 800000 in
omit inst in
theorem fsSelect5D (c : Instruction_Context) (b : BitVec 8) :
    fsForms8 b (Select_Legacy_1_Opcode_5D c true true true b) := by
  unfold fsForms8
  have rep : c.rep_prefix = 243 ∨ c.rep_prefix = 0 ∨ c.rep_prefix = 242 ∨
      (c.rep_prefix ≠ 243 ∧ c.rep_prefix ≠ 0 ∧ c.rep_prefix ≠ 242) := by omega
  rcases rep with r | r | r | ⟨r3,r0,r2⟩
  · by_cases md : b.extractLsb' 6 2 = 3#2 <;>
      simp [Select_Legacy_1_Opcode_5D,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,md,r]
  · by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
      simp [Select_Legacy_1_Opcode_5D,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,md,r,osz]
  · by_cases md : b.extractLsb' 6 2 = 3#2 <;>
      simp [Select_Legacy_1_Opcode_5D,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,md,r]
  · have e3 : (c.rep_prefix == 243) = false := beq_eq_false_iff_ne.mpr r3
    have e0 : (c.rep_prefix == 0) = false := beq_eq_false_iff_ne.mpr r0
    have e2 : (c.rep_prefix == 242) = false := beq_eq_false_iff_ne.mpr r2
    simp [Select_Legacy_1_Opcode_5D,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,e3,e0,e2]

set_option maxHeartbeats 800000 in
omit inst in
theorem fsSelect5F (c : Instruction_Context) (b : BitVec 8) :
    fsForms8 b (Select_Legacy_1_Opcode_5F c true true true b) := by
  unfold fsForms8
  have rep : c.rep_prefix = 243 ∨ c.rep_prefix = 0 ∨ c.rep_prefix = 242 ∨
      (c.rep_prefix ≠ 243 ∧ c.rep_prefix ≠ 0 ∧ c.rep_prefix ≠ 242) := by omega
  rcases rep with r | r | r | ⟨r3,r0,r2⟩
  · by_cases md : b.extractLsb' 6 2 = 3#2 <;>
      simp [Select_Legacy_1_Opcode_5F,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,md,r]
  · by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
      simp [Select_Legacy_1_Opcode_5F,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,md,r,osz]
  · by_cases md : b.extractLsb' 6 2 = 3#2 <;>
      simp [Select_Legacy_1_Opcode_5F,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,md,r]
  · have e3 : (c.rep_prefix == 243) = false := beq_eq_false_iff_ne.mpr r3
    have e0 : (c.rep_prefix == 0) = false := beq_eq_false_iff_ne.mpr r0
    have e2 : (c.rep_prefix == 242) = false := beq_eq_false_iff_ne.mpr r2
    simp [Select_Legacy_1_Opcode_5F,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,e3,e0,e2]

set_option maxHeartbeats 800000 in
omit inst in
theorem fsSelectC2 (c : Instruction_Context) (b : BitVec 8) :
    fsForms8 b (Select_Legacy_1_Opcode_C2 c true true true b) := by
  unfold fsForms8
  have rep : c.rep_prefix = 243 ∨ c.rep_prefix = 0 ∨ c.rep_prefix = 242 ∨
      (c.rep_prefix ≠ 243 ∧ c.rep_prefix ≠ 0 ∧ c.rep_prefix ≠ 242) := by omega
  rcases rep with r | r | r | ⟨r3,r0,r2⟩
  · by_cases md : b.extractLsb' 6 2 = 3#2 <;>
      simp [Select_Legacy_1_Opcode_C2,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,md,r]
  · by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
      simp [Select_Legacy_1_Opcode_C2,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,md,r,osz]
  · by_cases md : b.extractLsb' 6 2 = 3#2 <;>
      simp [Select_Legacy_1_Opcode_C2,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,md,r]
  · have e3 : (c.rep_prefix == 243) = false := beq_eq_false_iff_ne.mpr r3
    have e0 : (c.rep_prefix == 0) = false := beq_eq_false_iff_ne.mpr r0
    have e2 : (c.rep_prefix == 242) = false := beq_eq_false_iff_ne.mpr r2
    simp [Select_Legacy_1_Opcode_C2,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,e3,e0,e2]

theorem fsModC2 (op : Opcode i s true c ip 0xC2 n j keep) (d : DecoderState inst i s) :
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
    rw [decodeLegacy1_run_of_opcodeC2 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)]
    apply congrArg some
    unfold Decode_Legacy_1_Opcode_C2
    refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
      (s := afterFetches z j) rfl).trans ?_
    exact specM_bind_run_error _ _ (read z v)

theorem fsDecode5D (op : Opcode i s true c ip 0x5D n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode5D _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_5D
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.sse d
  apply Selected.sse2 d
  have choice := fsSelect5D c b
  unfold fsForms8 at choice
  rcases choice with ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fs5D_1 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fs5D_2 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fs5D_3 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fs5D_4 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fs5D_5 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fs5D_6 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fs5D_7 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fs5D_8 op d _ _ _ md)
  · apply Selected.lift sel
    exact gap op "unselected instruction form" (by decide +kernel)

theorem fsDecode5F (op : Opcode i s true c ip 0x5F n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode5F _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_5F
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.sse d
  apply Selected.sse2 d
  have choice := fsSelect5F c b
  unfold fsForms8 at choice
  rcases choice with ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fs5F_1 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fs5F_2 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fs5F_3 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fs5F_4 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fs5F_5 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fs5F_6 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fs5F_7 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fs5F_8 op d _ _ _ md)
  · apply Selected.lift sel
    exact gap op "unselected instruction form" (by decide +kernel)

theorem fsDecodeC2 (op : Opcode i s true c ip 0xC2 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcodeC2 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_C2
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.sse d
  apply Selected.sse2 d
  have choice := fsSelectC2 c b
  unfold fsForms8 at choice
  rcases choice with ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fsC2_1 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fsC2_2 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fsC2_3 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fsC2_4 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fsC2_5 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fsC2_6 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fsC2_7 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (fsC2_8 op d _ _ _ md)
  · apply Selected.lift sel
    exact gap op "unselected instruction form" (by decide +kernel)

end FxMove

open FxMove in
theorem Opcode.floatSelect [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (_gdt : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (_ports : PortBitmap s.external.ram) (_mx : FxState.ValidMXCSR s.MXCSR)
    (hit : x ∈ [0x5d,0x5f,0xc2]) : PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl
  · rcases op.floatMod d (by decide) with done | ⟨_,_,read⟩
    · exact done
    · exact fsDecode5D op d extra read
  · rcases op.floatMod d (by decide) with done | ⟨_,_,read⟩
    · exact done
    · exact fsDecode5F op d extra read
  · rcases fsModC2 op d with done | ⟨_,_,read⟩
    · exact done
    · exact fsDecodeC2 op d extra read

end Kernel.Proofs.Direct.UserInstr
