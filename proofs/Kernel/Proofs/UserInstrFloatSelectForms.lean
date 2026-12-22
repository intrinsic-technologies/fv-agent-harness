import Kernel.Proofs.UserInstrFloatSelectLanes
import Kernel.Proofs.UserInstrPackedMoveBase
import Kernel.Proofs.PrepCopySimd2A
import Kernel.Proofs.UserAccessMoves
import Kernel.Proofs.UserInstrOperandState

namespace Kernel.Proofs.Direct.UserInstr.FxMove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {x b : BitVec 8} {keep : Bool}

theorem fs5D_1 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.MINPS_XMMps_MEMps (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MINPS_XMMps_MEMps
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 128) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fsMinP 32 (by decide) _ _).bind (fun val => ?_)
  exact write op _ val

theorem fs5D_2 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.MINPS_XMMps_XMMps (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.MINPS_XMMps_XMMps
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fsMinP 32 (by decide) _ _).bind (fun val => ?_)
  exact write op _ val

theorem fs5D_3 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.MINPD_XMMpd_MEMpd (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MINPD_XMMpd_MEMpd
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 128) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fsMinP 64 (by decide) _ _).bind (fun val => ?_)
  exact write op _ val

theorem fs5D_4 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.MINPD_XMMpd_XMMpd (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.MINPD_XMMpd_XMMpd
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fsMinP 64 (by decide) _ _).bind (fun val => ?_)
  exact write op _ val

theorem fs5D_5 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.MINSS_XMMss_MEMss (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MINSS_XMMss_MEMss
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 32) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fsMinS 32 (by decide) _ _).bind (fun val => ?_)
  exact write op _ val

theorem fs5D_6 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.MINSS_XMMss_XMMss (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.MINSS_XMMss_XMMss
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 32 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fsMinS 32 (by decide) _ _).bind (fun val => ?_)
  exact write op _ val

theorem fs5D_7 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.MINSD_XMMsd_MEMsd (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MINSD_XMMsd_MEMsd
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 64) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fsMinS 64 (by decide) _ _).bind (fun val => ?_)
  exact write op _ val

theorem fs5D_8 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.MINSD_XMMsd_XMMsd (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.MINSD_XMMsd_XMMsd
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 64 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fsMinS 64 (by decide) _ _).bind (fun val => ?_)
  exact write op _ val

theorem fs5F_1 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.MAXPS_XMMps_MEMps (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MAXPS_XMMps_MEMps
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 128) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fsMaxP 32 (by decide) _ _).bind (fun val => ?_)
  exact write op _ val

theorem fs5F_2 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.MAXPS_XMMps_XMMps (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.MAXPS_XMMps_XMMps
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fsMaxP 32 (by decide) _ _).bind (fun val => ?_)
  exact write op _ val

theorem fs5F_3 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.MAXPD_XMMpd_MEMpd (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MAXPD_XMMpd_MEMpd
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 128) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fsMaxP 64 (by decide) _ _).bind (fun val => ?_)
  exact write op _ val

theorem fs5F_4 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.MAXPD_XMMpd_XMMpd (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.MAXPD_XMMpd_XMMpd
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fsMaxP 64 (by decide) _ _).bind (fun val => ?_)
  exact write op _ val

theorem fs5F_5 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.MAXSS_XMMss_MEMss (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MAXSS_XMMss_MEMss
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 32) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fsMaxS 32 (by decide) _ _).bind (fun val => ?_)
  exact write op _ val

theorem fs5F_6 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.MAXSS_XMMss_XMMss (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.MAXSS_XMMss_XMMss
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 32 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fsMaxS 32 (by decide) _ _).bind (fun val => ?_)
  exact write op _ val

theorem fs5F_7 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.MAXSD_XMMsd_MEMsd (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MAXSD_XMMsd_MEMsd
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 64) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fsMaxS 64 (by decide) _ _).bind (fun val => ?_)
  exact write op _ val

theorem fs5F_8 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.MAXSD_XMMsd_XMMsd (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.MAXSD_XMMsd_XMMsd
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 64 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fsMaxS 64 (by decide) _ _).bind (fun val => ?_)
  exact write op _ val

theorem fsC2_1 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CMPPS_XMMps_MEMps_IMMb (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CMPPS_XMMps_MEMps_IMMb
  refine Selected.addressImm d md (fun _ _ next _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  refine Selected.imm d next (fun _ _ => ?_)
  apply Selected.addAt
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 128) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  apply setsAdd
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fsCmpP 32 (by decide) _ _ _).bind (fun val => ?_)
  exact write op _ val

theorem fsC2_2 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.CMPPS_XMMps_XMMps_IMMb (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.CMPPS_XMMps_XMMps_IMMb
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  refine Selected.imm d _ (fun _ _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine regAt op d (canon3 op d) ?_
  apply setsAdd
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fsCmpP 32 (by decide) _ _ _).bind (fun val => ?_)
  exact write op _ val

theorem fsC2_3 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CMPPD_XMMpd_MEMpd_IMMb (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CMPPD_XMMpd_MEMpd_IMMb
  refine Selected.addressImm d md (fun _ _ next _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  refine Selected.imm d next (fun _ _ => ?_)
  apply Selected.addAt
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 128) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  apply setsAdd
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fsCmpP 64 (by decide) _ _ _).bind (fun val => ?_)
  exact write op _ val

theorem fsC2_4 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.CMPPD_XMMpd_XMMpd_IMMb (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.CMPPD_XMMpd_XMMpd_IMMb
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  refine Selected.imm d _ (fun _ _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine regAt op d (canon3 op d) ?_
  apply setsAdd
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fsCmpP 64 (by decide) _ _ _).bind (fun val => ?_)
  exact write op _ val

theorem fsC2_5 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CMPSS_XMMss_MEMss_IMMb (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CMPSS_XMMss_MEMss_IMMb
  refine Selected.addressImm d md (fun _ _ next _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  refine Selected.imm d next (fun _ _ => ?_)
  apply Selected.addAt
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 32) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  apply setsAdd
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fsCmpS 32 (by decide) _ _ _).bind (fun val => ?_)
  exact write op _ val

theorem fsC2_6 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.CMPSS_XMMss_XMMss_IMMb (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.CMPSS_XMMss_XMMss_IMMb
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 32 (by decide) (by decide) (fun _ => ?_)
  refine Selected.imm d _ (fun _ _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine regAt op d (canon3 op d) ?_
  apply setsAdd
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fsCmpS 32 (by decide) _ _ _).bind (fun val => ?_)
  exact write op _ val

theorem fsC2_7 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CMPSD_XMM_XMMsd_MEMsd_IMMb (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CMPSD_XMM_XMMsd_MEMsd_IMMb
  refine Selected.addressImm d md (fun _ _ next _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  refine Selected.imm d next (fun _ _ => ?_)
  apply Selected.addAt
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 64) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  apply setsAdd
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fsCmpS 64 (by decide) _ _ _).bind (fun val => ?_)
  exact write op _ val

theorem fsC2_8 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.CMPSD_XMM_XMMsd_XMMsd_IMMb (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.CMPSD_XMM_XMMsd_XMMsd_IMMb
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 64 (by decide) (by decide) (fun _ => ?_)
  refine Selected.imm d _ (fun _ _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine regAt op d (canon3 op d) ?_
  apply setsAdd
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fsCmpS 64 (by decide) _ _ _).bind (fun val => ?_)
  exact write op _ val

end Kernel.Proofs.Direct.UserInstr.FxMove
