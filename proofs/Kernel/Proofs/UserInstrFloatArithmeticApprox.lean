import Kernel.Proofs.UserInstrFloatArithmeticRecip
import Kernel.Proofs.UserInstrFloatArithmeticForms
import Kernel.Proofs.PrepPciSimdMod

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec X86.Runtime
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false
set_option linter.unusedSimpArgs false

open X86.Instructions.Operations

variable [inst : Bindings]

local macro "fq_steps" hb:term:max : tactic => `(tactic| (
  repeat' first
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.rcpLane $hb _
  | with_reducible exact Uniform.rsqrtLane $hb _
  | (with_reducible refine Uniform.fcLanes _ _ _ ?_
     intro i h₀ h₁ acc
     simp (disch := first | decide | (apply decide_eq_true; omega) | omega) only
       [assert_of_true, requireSliceElement_bitVec_eq_pure,
         requireAssignSliceElement_bitVec_eq_pure, pure_bind])
  ))

theorem Uniform.faRcpP (hb : RcpTotal inst) (a : Bits 128) : Uniform (RCPPf 32 128 a) := by
  unfold RCPPf
  simp (disch := decide) only [assert_of_true, stdPositiveDivide_eq_pure, stdZero_eq_pure,
    pure_bind]
  fq_steps hb

theorem Uniform.faRcpS (hb : RcpTotal inst) (a : Bits 128) (b : Bits 32) :
    Uniform (RCPSf 32 128 a b) := by
  unfold RCPSf
  simp (disch := first | decide | omega) only [assert_of_true, stdZero_eq_pure,
    requireSliceLow_bitVec_eq_pure, pure_bind]
  fq_steps hb

theorem Uniform.faRsqrtP (hb : RsqrtTotal inst) (a : Bits 128) : Uniform (RSQRTPf 32 128 a) := by
  unfold RSQRTPf
  simp (disch := decide) only [assert_of_true, stdPositiveDivide_eq_pure, stdZero_eq_pure,
    pure_bind]
  fq_steps hb

theorem Uniform.faRsqrtS (hb : RsqrtTotal inst) (a : Bits 128) (b : Bits 32) :
    Uniform (RSQRTSf 32 128 a b) := by
  unfold RSQRTSf
  simp (disch := first | decide | omega) only [assert_of_true, stdZero_eq_pure,
    requireSliceLow_bitVec_eq_pure, pure_bind]
  fq_steps hb

end Kernel.Proofs.Direct.UserInstr.Fx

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

theorem faRcpPsReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.RCPPS_XMMps_XMMps (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.RCPPS_XMMps_XMMps
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faRcpP (Fx.rcpTotal d) _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faRcpPsMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.RCPPS_XMMps_MEMps (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.RCPPS_XMMps_MEMps
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  intro decode
  refine Fx.Selected.read (op := op) (N := 128) decode d hs (by unfold UserAccess.Width; decide)
    canon fun _ => ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faRcpP (Fx.rcpTotal d) _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faRcpSsReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.RCPSS_XMMss_XMMss (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.RCPSS_XMMss_XMMss
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 32 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faRcpS (Fx.rcpTotal d) _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faRcpSsMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.RCPSS_XMMss_MEMss (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.RCPSS_XMMss_MEMss
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  intro decode
  refine Fx.Selected.read (op := op) (N := 32) decode d hs (by unfold UserAccess.Width; decide)
    canon fun _ => ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faRcpS (Fx.rcpTotal d) _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faRsqrtPsReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.RSQRTPS_XMMps_XMMps (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.RSQRTPS_XMMps_XMMps
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faRsqrtP (Fx.rsqrtTotal d) _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faRsqrtPsMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.RSQRTPS_XMMps_MEMps (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.RSQRTPS_XMMps_MEMps
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  intro decode
  refine Fx.Selected.read (op := op) (N := 128) decode d hs (by unfold UserAccess.Width; decide)
    canon fun _ => ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faRsqrtP (Fx.rsqrtTotal d) _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faRsqrtSsReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.RSQRTSS_XMMss_XMMss (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.RSQRTSS_XMMss_XMMss
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 32 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faRsqrtS (Fx.rsqrtTotal d) _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faRsqrtSsMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.RSQRTSS_XMMss_MEMss (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.RSQRTSS_XMMss_MEMss
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  intro decode
  refine Fx.Selected.read (op := op) (N := 32) decode d hs (by unfold UserAccess.Width; decide)
    canon fun _ => ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faRsqrtS (Fx.rsqrtTotal d) _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

omit inst in
theorem faSelect52 (c : Instruction_Context) (b : BitVec 8) (sse : Bool) :
    (Select_Legacy_1_Opcode_52 c true sse b = .ok 1 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_52 c true sse b = .ok 2 ∧ b.extractLsb' 6 2 = 3#2) ∨
    (Select_Legacy_1_Opcode_52 c true sse b = .ok 3 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_52 c true sse b = .ok 4 ∧ b.extractLsb' 6 2 = 3#2) ∨
    Select_Legacy_1_Opcode_52 c true sse b = .ok (-1) ∨
    Select_Legacy_1_Opcode_52 c true sse b = .ok (-2) ∨
    Select_Legacy_1_Opcode_52 c true sse b = .ok (-3) ∨
    Select_Legacy_1_Opcode_52 c true sse b = .ok (-4) ∨
    Select_Legacy_1_Opcode_52 c true sse b = .ok 0 := by
  by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
    cases sse <;>
    by_cases r0 : c.rep_prefix = 0 <;> by_cases r2 : c.rep_prefix = 242 <;>
    by_cases r3 : c.rep_prefix = 243 <;>
    simp_all [Select_Legacy_1_Opcode_52,x86_runtime,pure,Except.pure,
      HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr]

theorem faDecode52 (op : Opcode i s true c ip 0x52 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  obtain ⟨sse,_,_,cp⟩ := features d k
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode52 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_52
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.step sse (fun z v => (cp z v).1)
  rcases faSelect52 c b sse with ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | sel | sel | sel | sel | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faRsqrtPsMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faRsqrtPsReg op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faRsqrtSsMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faRsqrtSsReg op d _ _ _ md)
  all_goals first
    | (apply Selected.lift sel
       exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE" (by decide +kernel)))
    | (apply Selected.lift sel
       apply Selected.mode d
       try dsimp only
       split
       · intro decode
         refine FxMove.reg (k := k) op d (Fx.Sets.invalid _) ?_
         intro z v
         rw [decode z v]
         rfl
       · exact gap op "unselected instruction form" (by decide +kernel))

omit inst in
theorem faSelect53 (c : Instruction_Context) (b : BitVec 8) (sse : Bool) :
    (Select_Legacy_1_Opcode_53 c true sse b = .ok 1 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_53 c true sse b = .ok 2 ∧ b.extractLsb' 6 2 = 3#2) ∨
    (Select_Legacy_1_Opcode_53 c true sse b = .ok 3 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
    (Select_Legacy_1_Opcode_53 c true sse b = .ok 4 ∧ b.extractLsb' 6 2 = 3#2) ∨
    Select_Legacy_1_Opcode_53 c true sse b = .ok (-1) ∨
    Select_Legacy_1_Opcode_53 c true sse b = .ok (-2) ∨
    Select_Legacy_1_Opcode_53 c true sse b = .ok (-3) ∨
    Select_Legacy_1_Opcode_53 c true sse b = .ok (-4) ∨
    Select_Legacy_1_Opcode_53 c true sse b = .ok 0 := by
  by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
    cases sse <;>
    by_cases r0 : c.rep_prefix = 0 <;> by_cases r2 : c.rep_prefix = 242 <;>
    by_cases r3 : c.rep_prefix = 243 <;>
    simp_all [Select_Legacy_1_Opcode_53,x86_runtime,pure,Except.pure,
      HAnd.hAnd,AndOp.and,strictAnd,HOr.hOr,OrOp.or,strictOr]

theorem faDecode53 (op : Opcode i s true c ip 0x53 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  obtain ⟨sse,_,_,cp⟩ := features d k
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode53 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_53
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.step sse (fun z v => (cp z v).1)
  rcases faSelect53 c b sse with ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | sel | sel | sel | sel | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faRcpPsMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faRcpPsReg op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faRcpSsMem op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (faRcpSsReg op d _ _ _ md)
  all_goals first
    | (apply Selected.lift sel
       exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE" (by decide +kernel)))
    | (apply Selected.lift sel
       apply Selected.mode d
       try dsimp only
       split
       · intro decode
         refine FxMove.reg (k := k) op d (Fx.Sets.invalid _) ?_
         intro z v
         rw [decode z v]
         rfl
       · exact gap op "unselected instruction form" (by decide +kernel))

end Kernel.Proofs.Direct.UserInstr.FxMove
