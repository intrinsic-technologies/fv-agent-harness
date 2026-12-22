import Kernel.Proofs.UserInstrPackedMoveBase
import X86Proofs.Instructions.Movd.Operation
import X86Proofs.Instructions.Movdqu.Operation
import X86Proofs.Instructions.Movaps.Operation

namespace Kernel.Proofs.Direct.UserInstr.FxMove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {x b : BitVec 8} {keep : Bool}

theorem form6F_1 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3)
    (md : m ≠ 3) :
    Selected op k (Instructions.MOVDQU_XMMdq_MEMdq (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MOVDQU_XMMdq_MEMdq
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 128) (by unfold UserAccess.Width; decide) _ (fun src => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.lift (movu_operation src)).bind (fun val => ?_)
  exact write op _ val

theorem form6F_2 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.MOVDQU_XMMdq_XMMdq_0F6F (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MOVDQU_XMMdq_XMMdq_0F6F
  apply Selected.rm md
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.lift (movu_operation src)).bind (fun val => ?_)
  exact write op _ val

theorem form6F_3 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3)
    (md : m ≠ 3) :
    Selected op k (Instructions.MOVDQA_XMMdq_MEMdq (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MOVDQA_XMMdq_MEMdq
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 128) (by unfold UserAccess.Width; decide) _ (fun src => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.lift (mova_lanes_operation 32 (by decide) src)).bind (fun val => ?_)
  exact write op _ val

theorem form6F_4 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.MOVDQA_XMMdq_XMMdq_0F6F (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MOVDQA_XMMdq_XMMdq_0F6F
  apply Selected.rm md
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.lift (mova_lanes_operation 32 (by decide) src)).bind (fun val => ?_)
  exact write op _ val

theorem form6F_5 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3)
    (md : m ≠ 3) :
    Selected op k (Instructions.MOVQ_MMXq_MEMq_0F6F (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MOVQ_MMXq_MEMq_0F6F
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr0 d
  apply Selected.checkPending d
  intro decode
  refine Fx.Selected.read (op := op) (N := 64) decode d hs (by unfold UserAccess.Width; decide)
    canon fun _ => ?_
  apply Fx.Sets.setTOP
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift
    (mov_wdq_operation 64 64 64 (by decide) (by decide) (by decide) _)) fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.writeMMX _ _) fun _ => ?_
  exact Fx.Uniform.tagZero

theorem form6F_6 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (r rm : BitVec 3) :
    Selected op k (Instructions.MOVQ_MMXq_MMXq_0F6F (BitVec.add ip 2#64) c r rm) := by
  unfold Instructions.MOVQ_MMXq_MMXq_0F6F
  refine Selected.mmx _ (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr0 d
  apply Selected.checkPending d
  apply reg op d
  apply Fx.Sets.setTOP
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift
    (mov_wdq_operation 64 64 64 (by decide) (by decide) (by decide) _)) fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.writeMMX _ _) fun _ => ?_
  exact Fx.Uniform.tagZero

private def Forms6F (b : BitVec 8) (sel : Except (Runtime.Error Empty) Int) : Prop :=
  (sel = .ok 1 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 2 ∧ b.extractLsb' 6 2 = 3#2) ∨
  (sel = .ok 3 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 4 ∧ b.extractLsb' 6 2 = 3#2) ∨
  (sel = .ok 5 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 6 ∧ b.extractLsb' 6 2 = 3#2) ∨
  sel = .ok (-5) ∨
  sel = .ok (-6) ∨
  sel = .ok 0

omit inst in
private theorem select6F (c : Instruction_Context) (b : BitVec 8) (mm : Bool) :
    Forms6F b (Select_Legacy_1_Opcode_6F c true mm true b) := by
  by_cases md : b.extractLsb' 6 2 = 3#2 <;>
    simp [Select_Legacy_1_Opcode_6F,x86_runtime,pure,Except.pure,md,HAnd.hAnd,AndOp.and,strictAnd]
  all_goals repeat' split
  all_goals simp [Forms6F,md]

theorem move6F (op : Opcode i s true c ip 0x6F n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : PathReplay i s := by
  obtain ⟨r,k,fault,read⟩ := d.bytes.fetch (n := j) (BitVec.add ip 1#64)
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode6F _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_6F
  apply Selected.add 1
  cases r with
  | error e =>
    intro decode
    exact op.fetchError d k (fault e rfl) fun z v =>
      (decode z v).trans (congrArg some (specM_bind_run_error _ _ (read z v)))
  | ok b =>
    apply Selected.modRM (b := b) (k := k) read
    apply Selected.mode d
    obtain ⟨mm,hmm⟩ := Fx.mmx d k
    apply Selected.step mm (fun z v => readCPUIDFeature_run (hmm z v))
    apply Selected.sse2 d
    have choice := select6F c b mm
    unfold Forms6F at choice
    rcases choice with ⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|sel|sel|sel
    · apply Selected.lift sel
      apply Selected.add 2
      exact Selected.unit (form6F_1 op d extra _ _ _ md)
    · apply Selected.lift sel
      apply Selected.add 2
      exact Selected.unit (form6F_2 op d _ _ _ md)
    · apply Selected.lift sel
      apply Selected.add 2
      exact Selected.unit (form6F_3 op d extra _ _ _ md)
    · apply Selected.lift sel
      apply Selected.add 2
      exact Selected.unit (form6F_4 op d _ _ _ md)
    · apply Selected.lift sel
      apply Selected.add 2
      exact Selected.unit (form6F_5 op d extra _ _ _ md)
    · apply Selected.lift sel
      apply Selected.add 2
      exact Selected.unit (form6F_6 op d _ _)
    · apply Selected.lift sel
      exact Selected.unit (gap op "disabled decoder capability: CPUID_MMX" (by decide +kernel))
    · apply Selected.lift sel
      exact Selected.unit (gap op "disabled decoder capability: CPUID_MMX" (by decide +kernel))
    · apply Selected.lift sel
      exact gap op "unselected instruction form" (by decide +kernel)

end Kernel.Proofs.Direct.UserInstr.FxMove
