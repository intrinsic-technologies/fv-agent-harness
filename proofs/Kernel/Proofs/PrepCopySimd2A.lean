import Kernel.Proofs.PrepCopySimdRegs
import Kernel.Proofs.PrepCopySimdAccess
import Kernel.Proofs.ColdGuardFillSimdTags
import Kernel.Proofs.PrepCopySimdConversion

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

theorem form2A_1 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) :
    Selected op k (Instructions.CVTSI2SS_XMMss_GPR32d (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTSI2SS_XMMss_GPR32d
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src1 => ?_)
  refine Selected.gpr32 d _ (fun src2 => ?_)
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (scalar 32 32 (by decide) (by decide) c m src1 src2).bind (fun val => ?_)
  exact write op _ val

theorem form2A_2 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) :
    Selected op k (Instructions.CVTSI2SS_XMMss_GPR64q (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTSI2SS_XMMss_GPR64q
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src1 => ?_)
  refine Selected.gpr64 d _ (fun src2 => ?_)
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (scalar 64 32 (by decide) (by decide) c m src1 src2).bind (fun val => ?_)
  exact write op _ val

theorem form2A_3 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CVTSI2SS_XMMss_MEMd (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTSI2SS_XMMss_MEMd
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src1 => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 32) (by unfold UserAccess.Width; decide) _ (fun src2 => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (scalar 32 32 (by decide) (by decide) c m src1 src2).bind (fun val => ?_)
  exact write op _ val

theorem form2A_4 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CVTSI2SS_XMMss_MEMq (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTSI2SS_XMMss_MEMq
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src1 => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 64) (by unfold UserAccess.Width; decide) _ (fun src2 => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (scalar 64 32 (by decide) (by decide) c m src1 src2).bind (fun val => ?_)
  exact write op _ val

theorem form2A_5 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) :
    Selected op k (Instructions.CVTSI2SD_XMMsd_GPR32d (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTSI2SD_XMMsd_GPR32d
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src1 => ?_)
  refine Selected.gpr32 d _ (fun src2 => ?_)
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (scalar 32 64 (by decide) (by decide) c m src1 src2).bind (fun val => ?_)
  exact write op _ val

theorem form2A_6 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) :
    Selected op k (Instructions.CVTSI2SD_XMMsd_GPR64q (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTSI2SD_XMMsd_GPR64q
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src1 => ?_)
  refine Selected.gpr64 d _ (fun src2 => ?_)
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (scalar 64 64 (by decide) (by decide) c m src1 src2).bind (fun val => ?_)
  exact write op _ val

theorem form2A_7 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CVTSI2SD_XMMsd_MEMd (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTSI2SD_XMMsd_MEMd
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src1 => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 32) (by unfold UserAccess.Width; decide) _ (fun src2 => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (scalar 32 64 (by decide) (by decide) c m src1 src2).bind (fun val => ?_)
  exact write op _ val

theorem form2A_8 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CVTSI2SD_XMMsd_MEMq (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTSI2SD_XMMsd_MEMq
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src1 => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 64) (by unfold UserAccess.Width; decide) _ (fun src2 => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (scalar 64 64 (by decide) (by decide) c m src1 src2).bind (fun val => ?_)
  exact write op _ val

theorem form2A_9 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CVTPI2PD_XMMpd_MEMq (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTPI2PD_XMMpd_MEMq
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 64) (by unfold UserAccess.Width; decide) _ (fun src => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (piDouble c m src).bind (fun val => ?_)
  exact write op _ val

theorem form2A_10 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) :
    Selected op k (Instructions.CVTPI2PD_XMMpd_MMXq (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTPI2PD_XMMpd_MMXq
  refine Selected.mmx _ (fun src => ?_)
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply Selected.checkPending d
  apply reg op d
  apply Fx.Sets.setTOP
  refine Fx.Uniform.thenSets ?_ (fun v => ?_)
  · exact Fx.Uniform.value (v := (0 : BitVec 16)) (fun _ => rfl)
  refine (Fx.Uniform.tag v).thenSets (fun _ => ?_)
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (piDouble c m (Runtime.BitSlice.get src 0 64)).bind (fun val => ?_)
  exact write op _ val

theorem form2A_11 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CVTPI2PS_XMMq_MEMq (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTPI2PS_XMMq_MEMq
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun old => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 64) (by unfold UserAccess.Width; decide) _ (fun src => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (piSingle old src).bind (fun val => ?_)
  exact write op _ val

theorem form2A_12 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (r rm : BitVec 3) :
    Selected op k (Instructions.CVTPI2PS_XMMq_MMXq (BitVec.add ip 2#64) c r rm) := by
  unfold Instructions.CVTPI2PS_XMMq_MMXq
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun old => ?_)
  refine Selected.mmx _ (fun src => ?_)
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply Selected.checkPending d
  apply reg op d
  apply Fx.Sets.setTOP
  refine Fx.Uniform.thenSets ?_ (fun v => ?_)
  · exact Fx.Uniform.value (v := (0 : BitVec 16)) (fun _ => rfl)
  refine (Fx.Uniform.tag v).thenSets (fun _ => ?_)
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (piSingle old (Runtime.BitSlice.get src 0 64)).bind (fun val => ?_)
  exact write op _ val

private def Forms2A (b : BitVec 8) (sel : Except (Runtime.Error Empty) Int) : Prop :=
  (sel = .ok 1 ∧ b.extractLsb' 6 2 = 3#2) ∨
  (sel = .ok 2 ∧ b.extractLsb' 6 2 = 3#2) ∨
  (sel = .ok 3 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 4 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 5 ∧ b.extractLsb' 6 2 = 3#2) ∨
  (sel = .ok 6 ∧ b.extractLsb' 6 2 = 3#2) ∨
  (sel = .ok 7 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 8 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 9 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 10 ∧ b.extractLsb' 6 2 = 3#2) ∨
  (sel = .ok 11 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 12 ∧ b.extractLsb' 6 2 = 3#2) ∨
  sel = .ok 0

omit inst in
private theorem select2A (c : Instruction_Context) (b : BitVec 8) :
    Forms2A b (Select_Legacy_1_Opcode_2A c true true true b) := by
  by_cases md : b.extractLsb' 6 2 = 3#2 <;>
    simp [Select_Legacy_1_Opcode_2A,x86_runtime,pure,Except.pure,md,HAnd.hAnd,AndOp.and,strictAnd]
  all_goals repeat' split
  all_goals simp [Forms2A,md]

theorem move2A (op : Opcode i s true c ip 0x2A n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (read : Fx.ModByte i s ip j k b) :
    PathReplay i s := by
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode2A _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_2A
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.sse d
  apply Selected.sse2 d
  have choice := select2A c b
  unfold Forms2A at choice
  rcases choice with ⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form2A_1 op d _ _ _)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form2A_2 op d _ _ _)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form2A_3 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form2A_4 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form2A_5 op d _ _ _)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form2A_6 op d _ _ _)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form2A_7 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form2A_8 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form2A_9 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form2A_10 op d _ _ _)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form2A_11 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form2A_12 op d _ _)
  · apply Selected.lift sel
    exact gap op "unselected instruction form" (by decide +kernel)

end FxMove
end Kernel.Proofs.Direct.UserInstr
