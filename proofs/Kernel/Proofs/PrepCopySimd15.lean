import Kernel.Proofs.PrepCopySimdRegs
import Kernel.Proofs.PrepCopySimdAccess
import X86Proofs.Instructions.Punpckh.Operation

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

theorem form15_1 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.UNPCKHPD_XMMpd_MEMdq (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.UNPCKHPD_XMMpd_MEMdq
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src1 => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 128) (by unfold UserAccess.Width; decide) _ (fun src2 => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.lift (punpckh_operation 64 (by decide) src1 src2)).bind (fun val => ?_)
  exact write op _ val

theorem form15_2 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.UNPCKHPD_XMMpd_XMMq (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.UNPCKHPD_XMMpd_XMMq
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src1 => ?_)
  apply Selected.rm md
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src2 => ?_)
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.lift (punpckh_operation 64 (by decide) src1 src2)).bind (fun val => ?_)
  exact write op _ val

theorem form15_3 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.UNPCKHPS_XMMps_MEMdq (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.UNPCKHPS_XMMps_MEMdq
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src1 => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 128) (by unfold UserAccess.Width; decide) _ (fun src2 => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.lift (punpckh_operation 32 (by decide) src1 src2)).bind (fun val => ?_)
  exact write op _ val

theorem form15_4 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.UNPCKHPS_XMMps_XMMdq (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.UNPCKHPS_XMMps_XMMdq
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src1 => ?_)
  apply Selected.rm md
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src2 => ?_)
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.lift (punpckh_operation 32 (by decide) src1 src2)).bind (fun val => ?_)
  exact write op _ val

private def Forms15 (b : BitVec 8) (sel : Except (Runtime.Error Empty) Int) : Prop :=
  (sel = .ok 1 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 2 ∧ b.extractLsb' 6 2 = 3#2) ∨
  (sel = .ok 3 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 4 ∧ b.extractLsb' 6 2 = 3#2) ∨
  sel = .ok 0

omit inst in
private theorem select15 (c : Instruction_Context) (b : BitVec 8) :
    Forms15 b (Select_Legacy_1_Opcode_15 c true true true b) := by
  by_cases md : b.extractLsb' 6 2 = 3#2 <;>
    simp [Select_Legacy_1_Opcode_15,x86_runtime,pure,Except.pure,md,HAnd.hAnd,AndOp.and,strictAnd]
  all_goals repeat' split
  all_goals simp [Forms15,md]

theorem move15 (op : Opcode i s true c ip 0x15 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (read : Fx.ModByte i s ip j k b) :
    PathReplay i s := by
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode15 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_15
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.sse d
  apply Selected.sse2 d
  have choice := select15 c b
  unfold Forms15 at choice
  rcases choice with ⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form15_1 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form15_2 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form15_3 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form15_4 op d _ _ _ md)
  · apply Selected.lift sel
    exact gap op "unselected instruction form" (by decide +kernel)

end FxMove
end Kernel.Proofs.Direct.UserInstr
