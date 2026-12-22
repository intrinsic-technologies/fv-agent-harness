import Kernel.Proofs.UserInstrPackedShuffle
import X86Proofs.Step.Decode.Legacy1OpcodeC4
import X86Proofs.Step.Decode.Legacy1OpcodeC5
import X86Proofs.Step.Decode.Legacy1OpcodeC6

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
theorem psSelectC4 (c : Instruction_Context) (b : BitVec 8) (mmx sse2 : Bool) :
    Select_Legacy_1_Opcode_C4 c true mmx sse2 b = .ok 1 ∨
    (Select_Legacy_1_Opcode_C4 c true mmx sse2 b = .ok 2 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    Select_Legacy_1_Opcode_C4 c true mmx sse2 b = .ok 3 ∨
    (Select_Legacy_1_Opcode_C4 c true mmx sse2 b = .ok 4 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    Select_Legacy_1_Opcode_C4 c true mmx sse2 b = .ok (-1) ∨
    Select_Legacy_1_Opcode_C4 c true mmx sse2 b = .ok (-2) ∨
    Select_Legacy_1_Opcode_C4 c true mmx sse2 b = .ok (-3) ∨
    Select_Legacy_1_Opcode_C4 c true mmx sse2 b = .ok (-4) ∨
    Select_Legacy_1_Opcode_C4 c true mmx sse2 b = .ok 0 := by
  by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
    cases mmx <;> cases sse2 <;>
    simp [Select_Legacy_1_Opcode_C4,x86_runtime,pure,Except.pure,md,osz,
      HAnd.hAnd,AndOp.and,strictAnd]

omit inst in
theorem psSelectC5 (c : Instruction_Context) (b : BitVec 8) (mmx sse2 : Bool) :
    Select_Legacy_1_Opcode_C5 c true mmx sse2 b = .ok 1 ∨
    (Select_Legacy_1_Opcode_C5 c true mmx sse2 b = .ok 2 ∧ b.extractLsb' 6 2 = 3#2) ∨
    Select_Legacy_1_Opcode_C5 c true mmx sse2 b = .ok (-1) ∨
    Select_Legacy_1_Opcode_C5 c true mmx sse2 b = .ok (-2) ∨
    Select_Legacy_1_Opcode_C5 c true mmx sse2 b = .ok 0 := by
  by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
    cases mmx <;> cases sse2 <;>
    simp [Select_Legacy_1_Opcode_C5,x86_runtime,pure,Except.pure,md,osz,
      HAnd.hAnd,AndOp.and,strictAnd]

omit inst in
theorem psSelectC6 (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) :
    (Select_Legacy_1_Opcode_C6 c true sse sse2 b = .ok 1 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_C6 c true sse sse2 b = .ok 2 ∧ b.extractLsb' 6 2 = 3#2) ∨
    (Select_Legacy_1_Opcode_C6 c true sse sse2 b = .ok 3 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_C6 c true sse sse2 b = .ok 4 ∧ b.extractLsb' 6 2 = 3#2) ∨
    Select_Legacy_1_Opcode_C6 c true sse sse2 b = .ok (-1) ∨
    Select_Legacy_1_Opcode_C6 c true sse sse2 b = .ok (-2) ∨
    Select_Legacy_1_Opcode_C6 c true sse sse2 b = .ok (-3) ∨
    Select_Legacy_1_Opcode_C6 c true sse sse2 b = .ok (-4) ∨
    Select_Legacy_1_Opcode_C6 c true sse sse2 b = .ok 0 := by
  by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
    cases sse <;> cases sse2 <;>
    simp [Select_Legacy_1_Opcode_C6,x86_runtime,pure,Except.pure,md,osz,
      HAnd.hAnd,AndOp.and,strictAnd]

theorem psMod (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (dec : Prefix.PM Unit)
    (run : ∀ z, Prefix.Variant i s z →
      (decoder true ip c).run (afterFetches z n) = dec.run (afterFetches z j))
    (fail : ∀ (z t : BusCpu) (e : Prefix.Error),
      (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,t) → dec.run z = some (.error e,t)) :
    PathReplay i s ∨ ∃ b k, Fx.ModByte i s ip j k b := by
  obtain ⟨r,k,fault,read⟩ := d.bytes.fetch (n := j) (BitVec.add ip 1#64)
  cases r with
  | ok b => exact .inr ⟨b,k,read⟩
  | error e =>
    obtain ⟨info,rfl,vec⟩ := fault e rfl
    refine .inl (FullReplay.path (.fault d.ready k info (vec.imp_right Or.inl) ?_))
    intro z v
    exact op.error v ((run z v).trans (fail _ _ _ (read z v)))

set_option hygiene false in
local macro "ps_fail" dec:ident : tactic => `(tactic| (
  intro z t e read
  unfold $dec
  refine (partialSpecM_bind_run _ _ (partialSpecM_liftM_run_of_ok rfl _)).trans ?_
  exact partialSpecM_bind_run_error _ _
    (show (Runtime.liftTotal (Mem_Fetch (BitVec.add ip 1#64) 8)).run z = some (.error e,t)
      from congrArg some read)))

theorem psModC4 (op : Opcode i s true c ip 0xc4 n j keep) (d : DecoderState inst i s) :
    PathReplay i s ∨ ∃ b k, Fx.ModByte i s ip j k b :=
  psMod op d _ (fun z v => decodeLegacy1_run_of_opcodeC4 _ _ _ _ op.legacy.1.1.2.1
    (d.mode.after v j) (op.read z v)) (by ps_fail Decode_Legacy_1_Opcode_C4)

theorem psModC5 (op : Opcode i s true c ip 0xc5 n j keep) (d : DecoderState inst i s) :
    PathReplay i s ∨ ∃ b k, Fx.ModByte i s ip j k b :=
  psMod op d _ (fun z v => decodeLegacy1_run_of_opcodeC5 _ _ _ _ op.legacy.1.1.2.1
    (d.mode.after v j) (op.read z v)) (by ps_fail Decode_Legacy_1_Opcode_C5)

theorem psModC6 (op : Opcode i s true c ip 0xc6 n j keep) (d : DecoderState inst i s) :
    PathReplay i s ∨ ∃ b k, Fx.ModByte i s ip j k b :=
  psMod op d _ (fun z v => decodeLegacy1_run_of_opcodeC6 _ _ _ _ op.legacy.1.1.2.1
    (d.mode.after v j) (op.read z v)) (by ps_fail Decode_Legacy_1_Opcode_C6)

theorem psGap (op : Opcode i s true c ip x n j keep) (msg : String)
    (tag : ("unimplemented feature: " ++ msg).startsWith "unimplemented feature: ") :
    PSel op k (Runtime.liftTotal (Unimplemented_Feature msg false true)) :=
  PSel.total (gap op msg tag)

theorem psMoveC4 (op : Opcode i s true c ip 0xc4 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  obtain ⟨_,t,f,cp⟩ := features d k
  refine PSel.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcodeC4 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_C4
  apply PSel.add 1
  apply PSel.modRM read
  apply PSel.mode d
  apply PSel.step f (fun z v => (cp z v).2.2)
  apply PSel.step t (fun z v => (cp z v).2.1)
  rcases psSelectC4 c b f t with sel | ⟨sel,md⟩ | sel | ⟨sel,md⟩ | sel | sel | sel | sel | sel
  · apply PSel.lift sel
    apply PSel.add 2
    exact PSel.unit (psPinsrwMmxGpr op d _ _)
  · apply PSel.lift sel
    apply PSel.add 2
    exact PSel.unit (psPinsrwMmxMem op d extra _ _ _ md)
  · apply PSel.lift sel
    apply PSel.add 2
    exact PSel.unit (psPinsrwXmmGpr op d _ _)
  · apply PSel.lift sel
    apply PSel.add 2
    exact PSel.unit (psPinsrwXmmMem op d extra _ _ _ md)
  all_goals first
    | (apply PSel.lift sel
       exact PSel.unit (psGap op "disabled decoder capability: CPUID_MMX" (by decide +kernel)))
    | (apply PSel.lift sel
       exact PSel.unit (psGap op "disabled decoder capability: CPUID_SSE2" (by decide +kernel)))
    | (apply PSel.lift sel
       exact psGap op "unselected instruction form" (by decide +kernel))

theorem psMoveC5 (op : Opcode i s true c ip 0xc5 n j keep) (d : DecoderState inst i s)
    (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  obtain ⟨_,t,f,cp⟩ := features d k
  refine PSel.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcodeC5 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_C5
  apply PSel.add 1
  apply PSel.modRM read
  apply PSel.mode d
  apply PSel.step f (fun z v => (cp z v).2.2)
  apply PSel.step t (fun z v => (cp z v).2.1)
  rcases psSelectC5 c b f t with sel | ⟨sel,md⟩ | sel | sel | sel
  · apply PSel.lift sel
    apply PSel.add 2
    exact PSel.unit (psPextrwMmx op d _ _)
  · apply PSel.lift sel
    apply PSel.add 2
    exact PSel.unit (psPextrwXmm op d _ _ _ md)
  · apply PSel.lift sel
    exact PSel.unit (psGap op "disabled decoder capability: CPUID_MMX" (by decide +kernel))
  · apply PSel.lift sel
    exact PSel.unit (psGap op "disabled decoder capability: CPUID_SSE2" (by decide +kernel))
  · apply PSel.lift sel
    apply PSel.mode d
    apply PSel.branch d
    apply PSel.mode d
    apply PSel.branch d
    apply PSel.mode d
    apply PSel.branch d
    exact psGap op "unselected instruction form" (by decide +kernel)

theorem psMoveC6 (op : Opcode i s true c ip 0xc6 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  obtain ⟨a,t,_,cp⟩ := features d k
  refine PSel.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcodeC6 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_C6
  apply PSel.add 1
  apply PSel.modRM read
  apply PSel.mode d
  apply PSel.step a (fun z v => (cp z v).1)
  apply PSel.step t (fun z v => (cp z v).2.1)
  rcases psSelectC6 c b a t with ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | sel | sel | sel |
      sel | sel
  · apply PSel.lift sel
    apply PSel.add 2
    exact PSel.unit (psShufpdMem op d extra _ _ _ md)
  · apply PSel.lift sel
    apply PSel.add 2
    exact PSel.unit (psShufpdReg op d _ _ _ md)
  · apply PSel.lift sel
    apply PSel.add 2
    exact PSel.unit (psShufpsMem op d extra _ _ _ md)
  · apply PSel.lift sel
    apply PSel.add 2
    exact PSel.unit (psShufpsReg op d _ _ _ md)
  all_goals first
    | (apply PSel.lift sel
       exact PSel.unit (psGap op "disabled decoder capability: CPUID_SSE2" (by decide +kernel)))
    | (apply PSel.lift sel
       exact PSel.unit (psGap op "disabled decoder capability: CPUID_SSE" (by decide +kernel)))
    | (apply PSel.lift sel
       exact psGap op "unselected instruction form" (by decide +kernel))

end Kernel.Proofs.Direct.UserInstr.FxMove

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false

theorem Opcode.packedShuffle [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (hit : x ∈ [0xc4,0xc5,0xc6]) :
    PathReplay i s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl
  · rcases FxMove.psModC4 op d with done | ⟨b,k,read⟩
    · exact done
    · exact FxMove.psMoveC4 op d extra read
  · rcases FxMove.psModC5 op d with done | ⟨b,k,read⟩
    · exact done
    · exact FxMove.psMoveC5 op d read
  · rcases FxMove.psModC6 op d with done | ⟨b,k,read⟩
    · exact done
    · exact FxMove.psMoveC6 op d extra read

end Kernel.Proofs.Direct.UserInstr
