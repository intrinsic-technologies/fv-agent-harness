import Kernel.Proofs.UserInstrControlMemoryState
import Kernel.Proofs.UserInstrControlMemoryExchange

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
theorem csBit3 (w : BitVec 3) :
    w = 0#3 ∨ w = 1#3 ∨ w = 2#3 ∨ w = 3#3 ∨ w = 4#3 ∨ w = 5#3 ∨ w = 6#3 ∨ w = 7#3 := by
  have h : w.toNat < 8 := w.isLt
  have e : w.toNat = 0 ∨ w.toNat = 1 ∨ w.toNat = 2 ∨ w.toNat = 3 ∨ w.toNat = 4 ∨
      w.toNat = 5 ∨ w.toNat = 6 ∨ w.toNat = 7 := by omega
  rcases e with e | e | e | e | e | e | e | e
  · exact .inl (BitVec.eq_of_toNat_eq e)
  · exact .inr (.inl (BitVec.eq_of_toNat_eq e))
  · exact .inr (.inr (.inl (BitVec.eq_of_toNat_eq e)))
  · exact .inr (.inr (.inr (.inl (BitVec.eq_of_toNat_eq e))))
  · exact .inr (.inr (.inr (.inr (.inl (BitVec.eq_of_toNat_eq e)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (BitVec.eq_of_toNat_eq e))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (BitVec.eq_of_toNat_eq e)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (BitVec.eq_of_toNat_eq e)))))))

omit inst in
theorem csRep (c : Instruction_Context) :
    c.rep_prefix = 0 ∨ c.rep_prefix = 242 ∨ c.rep_prefix = 243 ∨
    ((c.rep_prefix == 0) = false ∧ (c.rep_prefix == 242) = false ∧
      (c.rep_prefix == 243) = false) := by
  by_cases h0 : c.rep_prefix = 0
  · exact .inl h0
  by_cases h2 : c.rep_prefix = 242
  · exact .inr (.inl h2)
  by_cases h3 : c.rep_prefix = 243
  · exact .inr (.inr (.inl h3))
  exact .inr (.inr (.inr ⟨beq_eq_false_iff_ne.mpr h0,beq_eq_false_iff_ne.mpr h2,
    beq_eq_false_iff_ne.mpr h3⟩))

def CsOut (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) : Prop :=
    (Select_Legacy_1_Opcode_AE c true sse sse2 b = .ok 1 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_AE c true sse sse2 b = .ok 2 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_AE c true sse sse2 b = .ok 3 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    Select_Legacy_1_Opcode_AE c true sse sse2 b = .ok 4 ∨
    Select_Legacy_1_Opcode_AE c true sse sse2 b = .ok 5 ∨
    Select_Legacy_1_Opcode_AE c true sse sse2 b = .ok 6 ∨
    (Select_Legacy_1_Opcode_AE c true sse sse2 b = .ok 7 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_AE c true sse sse2 b = .ok 8 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_AE c true sse sse2 b = .ok 9 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_AE c true sse sse2 b = .ok 10 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    Select_Legacy_1_Opcode_AE c true sse sse2 b = .ok (-1) ∨
    Select_Legacy_1_Opcode_AE c true sse sse2 b = .ok (-2) ∨
    Select_Legacy_1_Opcode_AE c true sse sse2 b = .ok (-4) ∨
    Select_Legacy_1_Opcode_AE c true sse sse2 b = .ok (-5) ∨
    Select_Legacy_1_Opcode_AE c true sse sse2 b = .ok (-6) ∨
    Select_Legacy_1_Opcode_AE c true sse sse2 b = .ok 0

set_option linter.unusedSimpArgs false in
omit inst in
theorem csSel00 (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) (md : ¬ b.extractLsb' 6 2 = 3#2)
    (r : b.extractLsb' 3 3 = 0#3) : CsOut c b sse sse2 := by
  unfold CsOut
  cases osz : c.osz_prefix_present <;> rcases vmBit c.rex_w with hw | hw <;> rcases csRep c with p | p | p | ⟨p0,p2,p3⟩ <;> simp [*,Select_Legacy_1_Opcode_AE,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr]

set_option linter.unusedSimpArgs false in
omit inst in
theorem csSel01 (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) (md : ¬ b.extractLsb' 6 2 = 3#2)
    (r : b.extractLsb' 3 3 = 1#3) : CsOut c b sse sse2 := by
  unfold CsOut
  cases osz : c.osz_prefix_present <;> rcases vmBit c.rex_w with hw | hw <;> simp [*,Select_Legacy_1_Opcode_AE,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr]

set_option linter.unusedSimpArgs false in
omit inst in
theorem csSel02 (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) (md : ¬ b.extractLsb' 6 2 = 3#2)
    (r : b.extractLsb' 3 3 = 2#3) : CsOut c b sse sse2 := by
  unfold CsOut
  cases osz : c.osz_prefix_present <;> rcases csRep c with p | p | p | ⟨p0,p2,p3⟩ <;> cases sse <;> simp [*,Select_Legacy_1_Opcode_AE,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr]

set_option linter.unusedSimpArgs false in
omit inst in
theorem csSel03 (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) (md : ¬ b.extractLsb' 6 2 = 3#2)
    (r : b.extractLsb' 3 3 = 3#3) : CsOut c b sse sse2 := by
  unfold CsOut
  cases osz : c.osz_prefix_present <;> rcases csRep c with p | p | p | ⟨p0,p2,p3⟩ <;> cases sse <;> simp [*,Select_Legacy_1_Opcode_AE,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr]

set_option linter.unusedSimpArgs false in
omit inst in
theorem csSel04 (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) (md : ¬ b.extractLsb' 6 2 = 3#2)
    (r : b.extractLsb' 3 3 = 4#3) : CsOut c b sse sse2 := by
  unfold CsOut
  simp [*,Select_Legacy_1_Opcode_AE,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr]

set_option linter.unusedSimpArgs false in
omit inst in
theorem csSel05 (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) (md : ¬ b.extractLsb' 6 2 = 3#2)
    (r : b.extractLsb' 3 3 = 5#3) : CsOut c b sse sse2 := by
  unfold CsOut
  simp [*,Select_Legacy_1_Opcode_AE,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr]

set_option linter.unusedSimpArgs false in
omit inst in
theorem csSel06 (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) (md : ¬ b.extractLsb' 6 2 = 3#2)
    (r : b.extractLsb' 3 3 = 6#3) : CsOut c b sse sse2 := by
  unfold CsOut
  simp [*,Select_Legacy_1_Opcode_AE,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr]

set_option linter.unusedSimpArgs false in
omit inst in
theorem csSel07 (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) (md : ¬ b.extractLsb' 6 2 = 3#2)
    (r : b.extractLsb' 3 3 = 7#3) : CsOut c b sse sse2 := by
  unfold CsOut
  cases osz : c.osz_prefix_present <;> rcases csRep c with p | p | p | ⟨p0,p2,p3⟩ <;> simp [*,Select_Legacy_1_Opcode_AE,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr]

set_option linter.unusedSimpArgs false in
omit inst in
theorem csSel10 (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) (md : b.extractLsb' 6 2 = 3#2)
    (r : b.extractLsb' 3 3 = 0#3) : CsOut c b sse sse2 := by
  unfold CsOut
  simp [*,Select_Legacy_1_Opcode_AE,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr]

set_option linter.unusedSimpArgs false in
omit inst in
theorem csSel11 (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) (md : b.extractLsb' 6 2 = 3#2)
    (r : b.extractLsb' 3 3 = 1#3) : CsOut c b sse sse2 := by
  unfold CsOut
  simp [*,Select_Legacy_1_Opcode_AE,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr]

set_option linter.unusedSimpArgs false in
omit inst in
theorem csSel12 (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) (md : b.extractLsb' 6 2 = 3#2)
    (r : b.extractLsb' 3 3 = 2#3) : CsOut c b sse sse2 := by
  unfold CsOut
  simp [*,Select_Legacy_1_Opcode_AE,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr]

set_option linter.unusedSimpArgs false in
omit inst in
theorem csSel13 (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) (md : b.extractLsb' 6 2 = 3#2)
    (r : b.extractLsb' 3 3 = 3#3) : CsOut c b sse sse2 := by
  unfold CsOut
  simp [*,Select_Legacy_1_Opcode_AE,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr]

set_option linter.unusedSimpArgs false in
omit inst in
theorem csSel14 (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) (md : b.extractLsb' 6 2 = 3#2)
    (r : b.extractLsb' 3 3 = 4#3) : CsOut c b sse sse2 := by
  unfold CsOut
  simp [*,Select_Legacy_1_Opcode_AE,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr]

set_option linter.unusedSimpArgs false in
omit inst in
theorem csSel15 (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) (md : b.extractLsb' 6 2 = 3#2)
    (r : b.extractLsb' 3 3 = 5#3) : CsOut c b sse sse2 := by
  unfold CsOut
  cases osz : c.osz_prefix_present <;> rcases csRep c with p | p | p | ⟨p0,p2,p3⟩ <;> cases sse2 <;> simp [*,Select_Legacy_1_Opcode_AE,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr]

set_option linter.unusedSimpArgs false in
omit inst in
theorem csSel16 (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) (md : b.extractLsb' 6 2 = 3#2)
    (r : b.extractLsb' 3 3 = 6#3) : CsOut c b sse sse2 := by
  unfold CsOut
  cases osz : c.osz_prefix_present <;> rcases csRep c with p | p | p | ⟨p0,p2,p3⟩ <;> cases sse2 <;> simp [*,Select_Legacy_1_Opcode_AE,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr]

set_option linter.unusedSimpArgs false in
omit inst in
theorem csSel17 (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) (md : b.extractLsb' 6 2 = 3#2)
    (r : b.extractLsb' 3 3 = 7#3) : CsOut c b sse sse2 := by
  unfold CsOut
  cases osz : c.osz_prefix_present <;> rcases csRep c with p | p | p | ⟨p0,p2,p3⟩ <;> cases sse <;> simp [*,Select_Legacy_1_Opcode_AE,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr]

omit inst in
theorem csSelectAE (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) :
    CsOut c b sse sse2 := by
  by_cases md : b.extractLsb' 6 2 = 3#2 <;>
    rcases csBit3 (b.extractLsb' 3 3) with r | r | r | r | r | r | r | r

  · exact csSel10 c b sse sse2 md r
  · exact csSel11 c b sse sse2 md r
  · exact csSel12 c b sse sse2 md r
  · exact csSel13 c b sse sse2 md r
  · exact csSel14 c b sse sse2 md r
  · exact csSel15 c b sse sse2 md r
  · exact csSel16 c b sse sse2 md r
  · exact csSel17 c b sse sse2 md r
  · exact csSel00 c b sse sse2 md r
  · exact csSel01 c b sse sse2 md r
  · exact csSel02 c b sse sse2 md r
  · exact csSel03 c b sse sse2 md r
  · exact csSel04 c b sse sse2 md r
  · exact csSel05 c b sse sse2 md r
  · exact csSel06 c b sse sse2 md r
  · exact csSel07 c b sse sse2 md r

theorem csModAE (op : Opcode i s true c ip 0xae n j keep) (d : DecoderState inst i s) :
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
    rw [decodeLegacy1_run_of_opcodeAE _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)]
    apply congrArg some
    unfold Decode_Legacy_1_Opcode_AE
    refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
      (s := afterFetches z j) rfl).trans ?_
    exact specM_bind_run_error _ _ (read z v)

theorem csLast (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s) (b : BitVec 8) :
    Selected op k (do
      Fault_Legacy_1_Opcode_AE_CPUID_1 ip c b
      Fault_Legacy_1_Opcode_AE_CPUID_2 ip c b
      Unimplemented_Feature "unselected instruction form" false true) := by
  refine stops op d (msg := "unimplemented feature: unselected instruction form")
    (by decide +kernel) ?_
  have env := d.hardware.machine.env
  have mode := d.mode
  have mem := d.bytes
  have fsgsbase (j : Nat) : Prefix.ReadsUd i s j (CR4.FSGSBASE : Prefix.SM Runtime.Bit) := by
    unfold CR4.FSGSBASE
    reads_ud
  have osxsave (j : Nat) : Prefix.ReadsUd i s j (CR4.OSXSAVE : Prefix.SM Runtime.Bit) := by
    unfold CR4.OSXSAVE
    reads_ud
  have f1 (j : Nat) : Prefix.ReadsUd i s j (Fault_Legacy_1_Opcode_AE_CPUID_1 ip c b) := by
    unfold Fault_Legacy_1_Opcode_AE_CPUID_1
    reads_ud
  have f2 (j : Nat) : Prefix.ReadsUd i s j (Fault_Legacy_1_Opcode_AE_CPUID_2 ip c b) := by
    unfold Fault_Legacy_1_Opcode_AE_CPUID_2
    reads_ud
  exact Prefix.Stops.bind _ _ (f1 _) fun _ _ => Prefix.Stops.bind _ _ (f2 _) fun _ _ =>
    Prefix.Stops.report _ fun _ => rfl

theorem csMoveAEWith (op : Opcode i s true c ip 0xae n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (read : Fx.ModByte i s ip j k b)
    (rstor : ∀ l (m : BitVec 2) (rm : BitVec 3), m ≠ 3 →
      Selected op l (Instructions.FXRSTOR_MEMmfpxenv (BitVec.add ip 2#64) c m rm))
    (rstor64 : ∀ l (m : BitVec 2) (rm : BitVec 3), m ≠ 3 →
      Selected op l (Instructions.FXRSTOR64_MEMmfpxenv (BitVec.add ip 2#64) c m rm))
    (save : ∀ l (m : BitVec 2) (rm : BitVec 3), m ≠ 3 →
      Selected op l (Instructions.FXSAVE_MEMmfpxenv (BitVec.add ip 2#64) c m rm))
    (save64 : ∀ l (m : BitVec 2) (rm : BitVec 3), m ≠ 3 →
      Selected op l (Instructions.FXSAVE64_MEMmfpxenv (BitVec.add ip 2#64) c m rm)) :
    PathReplay i s := by
  obtain ⟨a,t,_,cp⟩ := features d k
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcodeAE _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_AE
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.step a (fun z v => (cp z v).1)
  apply Selected.step t (fun z v => (cp z v).2.1)
  have out := csSelectAE c b a t
  unfold CsOut at out
  rcases out with ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | sel | sel | sel | ⟨sel,md⟩ | ⟨sel,md⟩ |
      ⟨sel,md⟩ | ⟨sel,md⟩ | sel | sel | sel | sel | sel | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (csLdmxcsr op d extra _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (csStmxcsrForm op d extra _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (csClflushForm op d extra _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (csLfence op d)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (csSfence op d)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (csMfence op d)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (rstor _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (rstor64 _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (save _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (save64 _ _ _ md)
  all_goals first
    | (apply Selected.lift sel
       exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE" (by decide +kernel)))
    | (apply Selected.lift sel
       exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE2" (by decide +kernel)))
    | (apply Selected.lift sel
       repeat (first | apply Selected.mode d | apply Selected.branch d)
       exact csLast op d b)

end Kernel.Proofs.Direct.UserInstr.FxMove
