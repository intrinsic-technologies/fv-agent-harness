import Kernel.Proofs.UserInstrVectorMove

namespace Kernel.Proofs.Direct.UserInstr.FxMove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {x b : BitVec 8} {keep : Bool}

omit inst in
theorem vmBit (w : BitVec 1) : w = 0#1 ∨ w = 1#1 := by
  have h : w.toNat < 2 := w.isLt
  rcases Nat.lt_or_ge w.toNat 1 with h' | h'
  · left
    apply BitVec.eq_of_toNat_eq
    show w.toNat = 0
    omega
  · right
    apply BitVec.eq_of_toNat_eq
    show w.toNat = 1
    omega

omit inst in
theorem vmSelect6E (c : Instruction_Context) (b : BitVec 8) (mmx sse2 : Bool) :
    Select_Legacy_1_Opcode_6E c true mmx sse2 b = .ok 1 ∨
    (Select_Legacy_1_Opcode_6E c true mmx sse2 b = .ok 2 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    Select_Legacy_1_Opcode_6E c true mmx sse2 b = .ok 3 ∨
    (Select_Legacy_1_Opcode_6E c true mmx sse2 b = .ok 4 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    Select_Legacy_1_Opcode_6E c true mmx sse2 b = .ok 5 ∨
    (Select_Legacy_1_Opcode_6E c true mmx sse2 b = .ok 6 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    Select_Legacy_1_Opcode_6E c true mmx sse2 b = .ok 7 ∨
    (Select_Legacy_1_Opcode_6E c true mmx sse2 b = .ok 8 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    Select_Legacy_1_Opcode_6E c true mmx sse2 b = .ok (-1) ∨
    Select_Legacy_1_Opcode_6E c true mmx sse2 b = .ok (-2) ∨
    Select_Legacy_1_Opcode_6E c true mmx sse2 b = .ok (-3) ∨
    Select_Legacy_1_Opcode_6E c true mmx sse2 b = .ok (-4) ∨
    Select_Legacy_1_Opcode_6E c true mmx sse2 b = .ok (-5) ∨
    Select_Legacy_1_Opcode_6E c true mmx sse2 b = .ok (-6) ∨
    Select_Legacy_1_Opcode_6E c true mmx sse2 b = .ok (-7) ∨
    Select_Legacy_1_Opcode_6E c true mmx sse2 b = .ok (-8) ∨
    Select_Legacy_1_Opcode_6E c true mmx sse2 b = .ok 0 := by
  by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
    rcases vmBit c.rex_w with hw | hw <;> cases mmx <;> cases sse2 <;>
    simp [Select_Legacy_1_Opcode_6E,x86_runtime,pure,Except.pure,md,osz,hw,
      HAnd.hAnd,AndOp.and,strictAnd]

omit inst in
theorem vmSelect7E (c : Instruction_Context) (b : BitVec 8) (mmx sse2 : Bool) :
    (Select_Legacy_1_Opcode_7E c true mmx sse2 b = .ok 1 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_7E c true mmx sse2 b = .ok 2 ∧ b.extractLsb' 6 2 = 3#2) ∨
    Select_Legacy_1_Opcode_7E c true mmx sse2 b = .ok 3 ∨
    (Select_Legacy_1_Opcode_7E c true mmx sse2 b = .ok 4 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    Select_Legacy_1_Opcode_7E c true mmx sse2 b = .ok 5 ∨
    (Select_Legacy_1_Opcode_7E c true mmx sse2 b = .ok 6 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    Select_Legacy_1_Opcode_7E c true mmx sse2 b = .ok 7 ∨
    (Select_Legacy_1_Opcode_7E c true mmx sse2 b = .ok 8 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    Select_Legacy_1_Opcode_7E c true mmx sse2 b = .ok 9 ∨
    (Select_Legacy_1_Opcode_7E c true mmx sse2 b = .ok 10 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    Select_Legacy_1_Opcode_7E c true mmx sse2 b = .ok (-1) ∨
    Select_Legacy_1_Opcode_7E c true mmx sse2 b = .ok (-2) ∨
    Select_Legacy_1_Opcode_7E c true mmx sse2 b = .ok (-3) ∨
    Select_Legacy_1_Opcode_7E c true mmx sse2 b = .ok (-4) ∨
    Select_Legacy_1_Opcode_7E c true mmx sse2 b = .ok (-5) ∨
    Select_Legacy_1_Opcode_7E c true mmx sse2 b = .ok (-6) ∨
    Select_Legacy_1_Opcode_7E c true mmx sse2 b = .ok (-7) ∨
    Select_Legacy_1_Opcode_7E c true mmx sse2 b = .ok (-8) ∨
    Select_Legacy_1_Opcode_7E c true mmx sse2 b = .ok (-9) ∨
    Select_Legacy_1_Opcode_7E c true mmx sse2 b = .ok (-10) ∨
    Select_Legacy_1_Opcode_7E c true mmx sse2 b = .ok 0 := by
  have rep : c.rep_prefix = 243 ∨ c.rep_prefix = 0 ∨ c.rep_prefix = 242 ∨
      (c.rep_prefix ≠ 243 ∧ c.rep_prefix ≠ 0 ∧ c.rep_prefix ≠ 242) := by omega
  rcases rep with r | r | r | ⟨r3,r0,r2⟩
  · by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases sse2 <;>
      simp [Select_Legacy_1_Opcode_7E,x86_runtime,pure,Except.pure,md,r,
        HAnd.hAnd,AndOp.and,strictAnd]
  · by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
      rcases vmBit c.rex_w with hw | hw <;> cases mmx <;> cases sse2 <;>
      simp [Select_Legacy_1_Opcode_7E,x86_runtime,pure,Except.pure,md,osz,hw,r,
        HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr]
  · by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
      rcases vmBit c.rex_w with hw | hw <;> cases mmx <;> cases sse2 <;>
      simp [Select_Legacy_1_Opcode_7E,x86_runtime,pure,Except.pure,md,osz,hw,r,
        HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr]
  · have e3 : (c.rep_prefix == 243) = false := beq_eq_false_iff_ne.mpr r3
    have e0 : (c.rep_prefix == 0) = false := beq_eq_false_iff_ne.mpr r0
    have e2 : (c.rep_prefix == 242) = false := beq_eq_false_iff_ne.mpr r2
    simp [Select_Legacy_1_Opcode_7E,x86_runtime,pure,Except.pure,e3,e0,e2,
      HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr]

theorem vmMod6E (op : Opcode i s true c ip 0x6e n j keep) (d : DecoderState inst i s) :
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
    rw [decodeLegacy1_run_of_opcode6E _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)]
    apply congrArg some
    unfold Decode_Legacy_1_Opcode_6E
    refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
      (s := afterFetches z j) rfl).trans ?_
    exact specM_bind_run_error _ _ (read z v)

theorem vmMove6E (op : Opcode i s true c ip 0x6e n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  obtain ⟨_,t,f,cp⟩ := features d k
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode6E _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_6E
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.step f (fun z v => (cp z v).2.2)
  apply Selected.step t (fun z v => (cp z v).2.1)
  rcases vmSelect6E c b f t with sel | ⟨sel,md⟩ | sel | ⟨sel,md⟩ | sel | ⟨sel,md⟩ | sel |
      ⟨sel,md⟩ | sel | sel | sel | sel | sel | sel | sel | sel | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (vmMovdMmxGpr op d _ _)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (vmMovdMmxMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (vmMovqMmxGpr op d _ _)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (vmMovqMmxMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (vmMovdXmmGpr op d _ _)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (vmMovdXmmMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (vmMovqXmmGpr op d _ _)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (vmMovqXmmMem op d extra _ _ _ md)
  all_goals first
    | (apply Selected.lift sel
       exact Selected.unit (gap op "disabled decoder capability: CPUID_MMX" (by decide +kernel)))
    | (apply Selected.lift sel
       exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE2" (by decide +kernel)))
    | (apply Selected.lift sel
       exact gap op "unselected instruction form" (by decide +kernel))

theorem vmMove7E (op : Opcode i s true c ip 0x7e n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  obtain ⟨_,t,f,cp⟩ := features d k
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode7E _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_7E
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.step f (fun z v => (cp z v).2.2)
  apply Selected.step t (fun z v => (cp z v).2.1)
  rcases vmSelect7E c b f t with ⟨sel,md⟩ | ⟨sel,md⟩ | sel | ⟨sel,md⟩ | sel | ⟨sel,md⟩ | sel |
      ⟨sel,md⟩ | sel | ⟨sel,md⟩ | sel | sel | sel | sel | sel | sel | sel | sel | sel | sel | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (vmMovqXmmMemF3 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (vmMovqXmmXmm op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (vmMovdGprMmx op d _ _)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (vmMovdMemMmx op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (vmMovqGprMmx op d _ _)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (vmMovqMemMmx op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (vmMovdGprXmm op d _ _)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (vmMovdMemXmm op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (vmMovqGprXmm op d _ _)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (vmMovqMemXmm op d extra _ _ _ md)
  all_goals first
    | (apply Selected.lift sel
       exact Selected.unit (gap op "disabled decoder capability: CPUID_MMX" (by decide +kernel)))
    | (apply Selected.lift sel
       exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE2" (by decide +kernel)))
    | (apply Selected.lift sel
       exact gap op "unselected instruction form" (by decide +kernel))

end Kernel.Proofs.Direct.UserInstr.FxMove

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false

theorem Opcode.vectorTransfer [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (hit : x ∈ [0x6e,0x7e]) :
    PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl
  · rcases FxMove.vmMod6E op d with done | ⟨b,k,read⟩
    · exact done
    · exact FxMove.vmMove6E op d extra read
  · rcases op.fxMoveMod d (by unfold fxMove; decide) with done | ⟨b,k,read⟩
    · exact done
    · exact FxMove.vmMove7E op d extra read

end Kernel.Proofs.Direct.UserInstr
