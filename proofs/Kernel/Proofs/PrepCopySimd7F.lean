import Kernel.Proofs.PrepCopySimdRegs
import Kernel.Proofs.ColdGuardFillSimdTags
import Kernel.Proofs.ColdGuardFillSimdFeatures
import X86Proofs.Instructions.Movd.Operation
import X86Proofs.Instructions.Movdqu.Operation
import X86Proofs.Instructions.Movaps.Operation

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {x b : BitVec 8} {keep : Bool}

namespace FxMove

theorem form7F_1 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.MOVDQU_MEMdq_XMMdq (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MOVDQU_MEMdq_XMMdq
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply Selected.next
  apply Advanced.lift (movu_operation src)
  exact Advanced.store d hs canon (size := 128) (by unfold UserAccess.Width; decide) _ _ _

theorem form7F_2 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.MOVDQU_XMMdq_XMMdq_0F7F (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MOVDQU_XMMdq_XMMdq_0F7F
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src => ?_)
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.lift (movu_operation src)).bind (fun val => ?_)
  refine (Fx.Uniform.lift (rm_eq op md rm)).bind (fun _ => ?_)
  exact write op _ val

theorem form7F_3 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.MOVDQA_MEMdq_XMMdq (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MOVDQA_MEMdq_XMMdq
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply Selected.next
  apply Advanced.lift (mova_lanes_operation 32 (by decide) src)
  exact Advanced.store d hs canon (size := 128) (by unfold UserAccess.Width; decide) _ _ _

theorem form7F_4 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.MOVDQA_XMMdq_XMMdq_0F7F (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MOVDQA_XMMdq_XMMdq_0F7F
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src => ?_)
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.lift (mova_lanes_operation 32 (by decide) src)).bind (fun val => ?_)
  refine (Fx.Uniform.lift (rm_eq op md rm)).bind (fun _ => ?_)
  exact write op _ val

theorem form7F_5 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.MOVQ_MEMq_MMXq_0F7F (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MOVQ_MEMq_MMXq_0F7F
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.mmx _ (fun src => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.cr0 d
  apply Selected.pending d
  apply Tops.next
  apply Tagged.lift (mov_wdq_operation 64 64 64 (by decide) (by decide) (by decide) (Runtime.BitSlice.get src 0 64))
  exact Tagged.store d hs canon (size := 64) (by unfold UserAccess.Width; decide) _ _ _

theorem form7F_6 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (r rm : BitVec 3) :
    Selected op k (Instructions.MOVQ_MMXq_MMXq_0F7F (BitVec.add ip 2#64) c r rm) := by
  unfold Instructions.MOVQ_MMXq_MMXq_0F7F
  refine Selected.mmx _ (fun src => ?_)
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.cr0 d
  apply Selected.checkPending d
  apply reg op d
  apply Fx.Sets.setTOP
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.lift (mov_wdq_operation 64 64 64 (by decide) (by decide) (by decide) (Runtime.BitSlice.get src 0 64))).bind (fun val => ?_)
  exact (Fx.Uniform.writeMMX _ val).bind (fun _ => Fx.Uniform.tagZero)

private def Forms7F (b : BitVec 8) (sel : Except (Runtime.Error Empty) Int) : Prop :=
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
private theorem select7F (c : Instruction_Context) (b : BitVec 8) (mm : Bool) :
    Forms7F b (Select_Legacy_1_Opcode_7F c true mm true b) := by
  by_cases md : b.extractLsb' 6 2 = 3#2 <;>
    simp [Select_Legacy_1_Opcode_7F,x86_runtime,pure,Except.pure,md,HAnd.hAnd,AndOp.and,strictAnd]
  all_goals repeat' split
  all_goals simp [Forms7F,md]

theorem move7F (op : Opcode i s true c ip 0x7F n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (read : Fx.ModByte i s ip j k b) :
    PathReplay i s := by
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode7F _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_7F
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  obtain ⟨mm,hmm⟩ := Fx.mmx d k
  apply Selected.step mm (fun z v => readCPUIDFeature_run (hmm z v))
  apply Selected.sse2 d
  have choice := select7F c b mm
  unfold Forms7F at choice
  rcases choice with ⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|sel|sel|sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form7F_1 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form7F_2 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form7F_3 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form7F_4 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form7F_5 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form7F_6 op d _ _)
  · apply Selected.lift sel
    exact Selected.unit (gap op "disabled decoder capability: CPUID_MMX" (by decide +kernel))
  · apply Selected.lift sel
    exact Selected.unit (gap op "disabled decoder capability: CPUID_MMX" (by decide +kernel))
  · apply Selected.lift sel
    exact gap op "unselected instruction form" (by decide +kernel)

end FxMove
end Kernel.Proofs.Direct.UserInstr
