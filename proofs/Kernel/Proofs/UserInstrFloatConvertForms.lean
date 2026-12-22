import Kernel.Proofs.UserInstrFloatConvertLanes
import Kernel.Proofs.UserInstrFloatCompareForms
import Kernel.Proofs.PrepCopySimdRegs

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {x b : BitVec 8} {keep : Bool}

namespace FxMove

theorem fcv5A_1 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CVTPS2PD_XMMpd_MEMq (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTPS2PD_XMMpd_MEMq
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 64) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcvPs2Pd 64 (by decide) _).bind (fun _ => ?_)
  exact write op _ _

theorem fcv5A_2 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.CVTPS2PD_XMMpd_XMMq (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.CVTPS2PD_XMMpd_XMMq
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcvPs2Pd 128 (by decide) _).bind (fun _ => ?_)
  exact write op _ _

theorem fcv5A_3 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CVTPD2PS_XMMps_MEMpd (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTPD2PS_XMMps_MEMpd
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 128) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcvPd2Ps _ _ _).bind (fun _ => ?_)
  exact write op _ _

theorem fcv5A_4 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.CVTPD2PS_XMMps_XMMpd (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.CVTPD2PS_XMMps_XMMpd
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcvPd2Ps _ _ _).bind (fun _ => ?_)
  exact write op _ _

theorem fcv5A_5 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CVTSS2SD_XMMsd_MEMss (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTSS2SD_XMMsd_MEMss
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 32) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcvSs2Sd _ _).bind (fun _ => ?_)
  exact write op _ _

theorem fcv5A_6 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.CVTSS2SD_XMMsd_XMMss (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.CVTSS2SD_XMMsd_XMMss
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 32 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcvSs2Sd _ _).bind (fun _ => ?_)
  exact write op _ _

theorem fcv5A_7 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CVTSD2SS_XMMss_MEMsd (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTSD2SS_XMMss_MEMsd
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 64) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcvSd2Ss _ _ _ _).bind (fun _ => ?_)
  exact write op _ _

theorem fcv5A_8 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.CVTSD2SS_XMMss_XMMsd (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.CVTSD2SS_XMMss_XMMsd
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 64 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcvSd2Ss _ _ _ _).bind (fun _ => ?_)
  exact write op _ _

theorem fcv5B_1 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CVTDQ2PS_XMMps_MEMdq (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTDQ2PS_XMMps_MEMdq
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 128) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcvDq2Ps _ _ _).bind (fun _ => ?_)
  exact write op _ _

theorem fcv5B_2 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.CVTDQ2PS_XMMps_XMMdq (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.CVTDQ2PS_XMMps_XMMdq
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcvDq2Ps _ _ _).bind (fun _ => ?_)
  exact write op _ _

theorem fcv5B_3 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CVTPS2DQ_XMMdq_MEMps (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTPS2DQ_XMMdq_MEMps
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 128) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcvPs2Dq _ _ _).bind (fun _ => ?_)
  exact write op _ _

theorem fcv5B_4 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.CVTPS2DQ_XMMdq_XMMps (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.CVTPS2DQ_XMMdq_XMMps
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcvPs2Dq _ _ _).bind (fun _ => ?_)
  exact write op _ _

theorem fcv5B_5 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CVTTPS2DQ_XMMdq_MEMps (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTTPS2DQ_XMMdq_MEMps
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 128) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcvTps2Dq _).bind (fun _ => ?_)
  exact write op _ _

theorem fcv5B_6 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.CVTTPS2DQ_XMMdq_XMMps (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.CVTTPS2DQ_XMMdq_XMMps
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcvTps2Dq _).bind (fun _ => ?_)
  exact write op _ _

theorem fcvE6_1 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CVTDQ2PD_XMMpd_MEMq (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTDQ2PD_XMMpd_MEMq
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 64) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcvDq2Pd 64 (by decide) _ _ _).bind (fun _ => ?_)
  exact write op _ _

theorem fcvE6_2 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.CVTDQ2PD_XMMpd_XMMq (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.CVTDQ2PD_XMMpd_XMMq
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcvDq2Pd 128 (by decide) _ _ _).bind (fun _ => ?_)
  exact write op _ _

theorem fcvE6_3 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CVTTPD2DQ_XMMdq_MEMpd (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTTPD2DQ_XMMdq_MEMpd
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 128) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcvTpd2Dq _).bind (fun _ => ?_)
  exact write op _ _

theorem fcvE6_4 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.CVTTPD2DQ_XMMdq_XMMpd (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.CVTTPD2DQ_XMMdq_XMMpd
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcvTpd2Dq _).bind (fun _ => ?_)
  exact write op _ _

theorem fcvE6_5 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CVTPD2DQ_XMMdq_MEMpd (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTPD2DQ_XMMdq_MEMpd
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 128) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcvPd2Dq _ _ _).bind (fun _ => ?_)
  exact write op _ _

theorem fcvE6_6 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.CVTPD2DQ_XMMdq_XMMpd (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.CVTPD2DQ_XMMdq_XMMpd
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcvPd2Dq _ _ _).bind (fun _ => ?_)
  exact write op _ _

end FxMove
end Kernel.Proofs.Direct.UserInstr
