import Kernel.Proofs.PrepCopySimdRegs
import X86Proofs.Instructions.Movups.Operation
import X86Proofs.Instructions.Movss.Operation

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

theorem form11_1 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.MOVSD_XMM_XMMsd_XMMsd_0F11 (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MOVSD_XMM_XMMsd_XMMsd_0F11
  apply Selected.rm md
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src1 => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src2 => ?_)
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.lift (movs_reg_operation 64 (by decide) src1 src2)).bind (fun val => ?_)
  refine (Fx.Uniform.lift (rm_eq op md rm)).bind (fun _ => ?_)
  exact write op _ val

theorem form11_2 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.MOVSD_XMM_MEMsd_XMMsd_1 (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MOVSD_XMM_MEMsd_XMMsd_1
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply Selected.next
  apply Advanced.lift (movs_store_operation 64 (by decide) src)
  exact Advanced.store d hs canon (size := 64) (by unfold UserAccess.Width; decide) _ _ _

theorem form11_3 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.MOVSS_XMMss_XMMss_0F11 (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MOVSS_XMMss_XMMss_0F11
  apply Selected.rm md
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src1 => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src2 => ?_)
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.lift (movs_reg_operation 32 (by decide) src1 src2)).bind (fun val => ?_)
  refine (Fx.Uniform.lift (rm_eq op md rm)).bind (fun _ => ?_)
  exact write op _ val

theorem form11_4 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.MOVSS_MEMss_XMMss_1 (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MOVSS_MEMss_XMMss_1
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply Selected.next
  apply Advanced.lift (movs_store_operation 32 (by decide) src)
  exact Advanced.store d hs canon (size := 32) (by unfold UserAccess.Width; decide) _ _ _

theorem form11_5 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.MOVUPS_MEMps_XMMps (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MOVUPS_MEMps_XMMps
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply Selected.next
  apply Advanced.lift (movup_lanes_operation 32 (by decide) src)
  exact Advanced.store d hs canon (size := 128) (by unfold UserAccess.Width; decide) _ _ _

theorem form11_6 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.MOVUPS_XMMps_XMMps_0F11 (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MOVUPS_XMMps_XMMps_0F11
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src => ?_)
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.lift (movup_lanes_operation 32 (by decide) src)).bind (fun val => ?_)
  refine (Fx.Uniform.lift (rm_eq op md rm)).bind (fun _ => ?_)
  exact write op _ val

theorem form11_7 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.MOVUPD_MEMpd_XMMpd (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MOVUPD_MEMpd_XMMpd
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply Selected.next
  apply Advanced.lift (movup_lanes_operation 64 (by decide) src)
  exact Advanced.store d hs canon (size := 128) (by unfold UserAccess.Width; decide) _ _ _

theorem form11_8 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.MOVUPD_XMMpd_XMMpd_0F11 (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MOVUPD_XMMpd_XMMpd_0F11
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src => ?_)
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.lift (movup_lanes_operation 64 (by decide) src)).bind (fun val => ?_)
  refine (Fx.Uniform.lift (rm_eq op md rm)).bind (fun _ => ?_)
  exact write op _ val

private def Forms11 (b : BitVec 8) (sel : Except (Runtime.Error Empty) Int) : Prop :=
  (sel = .ok 1 ∧ b.extractLsb' 6 2 = 3#2) ∨
  (sel = .ok 2 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 3 ∧ b.extractLsb' 6 2 = 3#2) ∨
  (sel = .ok 4 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 5 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 6 ∧ b.extractLsb' 6 2 = 3#2) ∨
  (sel = .ok 7 ∧ b.extractLsb' 6 2 ≠ 3#2) ∨
  (sel = .ok 8 ∧ b.extractLsb' 6 2 = 3#2) ∨
  sel = .ok 0

omit inst in
private theorem select11 (c : Instruction_Context) (b : BitVec 8) :
    Forms11 b (Select_Legacy_1_Opcode_11 c true true true b) := by
  by_cases md : b.extractLsb' 6 2 = 3#2 <;>
    simp [Select_Legacy_1_Opcode_11,x86_runtime,pure,Except.pure,md,HAnd.hAnd,AndOp.and,strictAnd]
  all_goals repeat' split
  all_goals simp [Forms11,md]

theorem move11 (op : Opcode i s true c ip 0x11 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (read : Fx.ModByte i s ip j k b) :
    PathReplay i s := by
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode11 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_11
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.sse d
  apply Selected.sse2 d
  have choice := select11 c b
  unfold Forms11 at choice
  rcases choice with ⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|⟨sel,md⟩|sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form11_1 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form11_2 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form11_3 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form11_4 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form11_5 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form11_6 op d _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form11_7 op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (form11_8 op d _ _ _ md)
  · apply Selected.lift sel
    exact gap op "unselected instruction form" (by decide +kernel)

end FxMove
end Kernel.Proofs.Direct.UserInstr
