import Kernel.Proofs.UserInstrFloatCompareLanes
import Kernel.Proofs.PrepCopySimd2A
import Kernel.Proofs.UserInstrVectorMove
import Kernel.Proofs.UserAccessMoves
import Kernel.Proofs.UserInstrOperandState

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

theorem fc2C_1 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CVTTPD2PI_MMXq_MEMpd (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTTPD2PI_MMXq_MEMpd
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply Selected.checkPending d
  refine Selected.read d hs (size := 128) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  apply Fx.Sets.setTOP
  refine Fx.Uniform.thenSets ?_ (fun v => ?_)
  · exact Fx.Uniform.value (v := (0 : BitVec 16)) (fun _ => rfl)
  refine (Fx.Uniform.tag v).thenSets (fun _ => ?_)
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcCvttPd _).bind (fun _ => ?_)
  exact Fx.Uniform.writeMMX _ _

theorem fc2C_2 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.CVTTPD2PI_MMXq_XMMpd (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.CVTTPD2PI_MMXq_XMMpd
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply Selected.checkPending d
  apply reg op d
  apply Fx.Sets.setTOP
  refine Fx.Uniform.thenSets ?_ (fun v => ?_)
  · exact Fx.Uniform.value (v := (0 : BitVec 16)) (fun _ => rfl)
  refine (Fx.Uniform.tag v).thenSets (fun _ => ?_)
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcCvttPd _).bind (fun _ => ?_)
  exact Fx.Uniform.writeMMX _ _

theorem fc2C_3 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CVTTSD2SI_GPR32d_MEMsd (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTTSD2SI_GPR32d_MEMsd
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 64) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcCvttSi 64 64 32 (by decide) (by decide) (by decide) _).bind (fun _ => ?_)
  exact vmWriteGPR _ 32 (by decide) _

theorem fc2C_4 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.CVTTSD2SI_GPR32d_XMMsd (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.CVTTSD2SI_GPR32d_XMMsd
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcCvttSi 64 128 32 (by decide) (by decide) (by decide) _).bind (fun _ => ?_)
  exact vmWriteGPR _ 32 (by decide) _

theorem fc2C_5 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CVTTSD2SI_GPR64q_MEMsd (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTTSD2SI_GPR64q_MEMsd
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 64) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcCvttSi 64 64 64 (by decide) (by decide) (by decide) _).bind (fun _ => ?_)
  exact vmWriteGPR _ 64 (by decide) _

theorem fc2C_6 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.CVTTSD2SI_GPR64q_XMMsd (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.CVTTSD2SI_GPR64q_XMMsd
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcCvttSi 64 128 64 (by decide) (by decide) (by decide) _).bind (fun _ => ?_)
  exact vmWriteGPR _ 64 (by decide) _

theorem fc2C_7 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CVTTSS2SI_GPR32d_MEMss (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTTSS2SI_GPR32d_MEMss
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 32) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcCvttSi 32 32 32 (by decide) (by decide) (by decide) _).bind (fun _ => ?_)
  exact vmWriteGPR _ 32 (by decide) _

theorem fc2C_8 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.CVTTSS2SI_GPR32d_XMMss (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.CVTTSS2SI_GPR32d_XMMss
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcCvttSi 32 128 32 (by decide) (by decide) (by decide) _).bind (fun _ => ?_)
  exact vmWriteGPR _ 32 (by decide) _

theorem fc2C_9 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CVTTSS2SI_GPR64q_MEMss (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTTSS2SI_GPR64q_MEMss
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 32) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcCvttSi 32 32 64 (by decide) (by decide) (by decide) _).bind (fun _ => ?_)
  exact vmWriteGPR _ 64 (by decide) _

theorem fc2C_10 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.CVTTSS2SI_GPR64q_XMMss (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.CVTTSS2SI_GPR64q_XMMss
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcCvttSi 32 128 64 (by decide) (by decide) (by decide) _).bind (fun _ => ?_)
  exact vmWriteGPR _ 64 (by decide) _

theorem fc2C_11 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CVTTPS2PI_MMXq_MEMq (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTTPS2PI_MMXq_MEMq
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply Selected.checkPending d
  refine Selected.read d hs (size := 64) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  apply Fx.Sets.setTOP
  refine Fx.Uniform.thenSets ?_ (fun v => ?_)
  · exact Fx.Uniform.value (v := (0 : BitVec 16)) (fun _ => rfl)
  refine (Fx.Uniform.tag v).thenSets (fun _ => ?_)
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcCvttPs 64 (by decide) _).bind (fun _ => ?_)
  exact Fx.Uniform.writeMMX _ _

theorem fc2C_12 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.CVTTPS2PI_MMXq_XMMq (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.CVTTPS2PI_MMXq_XMMq
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply Selected.checkPending d
  apply reg op d
  apply Fx.Sets.setTOP
  refine Fx.Uniform.thenSets ?_ (fun v => ?_)
  · exact Fx.Uniform.value (v := (0 : BitVec 16)) (fun _ => rfl)
  refine (Fx.Uniform.tag v).thenSets (fun _ => ?_)
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcCvttPs 128 (by decide) _).bind (fun _ => ?_)
  exact Fx.Uniform.writeMMX _ _

theorem fc2D_1 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CVTSS2SI_GPR32d_MEMss (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTSS2SI_GPR32d_MEMss
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 32) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcCvtSi 32 32 32 (by decide) (by decide) (by decide) _ _ _).bind (fun _ => ?_)
  exact vmWriteGPR _ 32 (by decide) _

theorem fc2D_2 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.CVTSS2SI_GPR32d_XMMss (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.CVTSS2SI_GPR32d_XMMss
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcCvtSi 32 128 32 (by decide) (by decide) (by decide) _ _ _).bind (fun _ => ?_)
  exact vmWriteGPR _ 32 (by decide) _

theorem fc2D_3 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CVTSS2SI_GPR64q_MEMss (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTSS2SI_GPR64q_MEMss
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 32) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcCvtSi 32 32 64 (by decide) (by decide) (by decide) _ _ _).bind (fun _ => ?_)
  exact vmWriteGPR _ 64 (by decide) _

theorem fc2D_4 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.CVTSS2SI_GPR64q_XMMss (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.CVTSS2SI_GPR64q_XMMss
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcCvtSi 32 128 64 (by decide) (by decide) (by decide) _ _ _).bind (fun _ => ?_)
  exact vmWriteGPR _ 64 (by decide) _

theorem fc2D_5 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CVTSD2SI_GPR32d_MEMsd (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTSD2SI_GPR32d_MEMsd
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 64) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcCvtSi 64 64 32 (by decide) (by decide) (by decide) _ _ _).bind (fun _ => ?_)
  exact vmWriteGPR _ 32 (by decide) _

theorem fc2D_6 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.CVTSD2SI_GPR32d_XMMsd (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.CVTSD2SI_GPR32d_XMMsd
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcCvtSi 64 128 32 (by decide) (by decide) (by decide) _ _ _).bind (fun _ => ?_)
  exact vmWriteGPR _ 32 (by decide) _

theorem fc2D_7 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CVTSD2SI_GPR64q_MEMsd (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTSD2SI_GPR64q_MEMsd
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 64) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcCvtSi 64 64 64 (by decide) (by decide) (by decide) _ _ _).bind (fun _ => ?_)
  exact vmWriteGPR _ 64 (by decide) _

theorem fc2D_8 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.CVTSD2SI_GPR64q_XMMsd (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.CVTSD2SI_GPR64q_XMMsd
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcCvtSi 64 128 64 (by decide) (by decide) (by decide) _ _ _).bind (fun _ => ?_)
  exact vmWriteGPR _ 64 (by decide) _

theorem fc2D_9 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CVTPS2PI_MMXq_MEMq (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTPS2PI_MMXq_MEMq
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply Selected.checkPending d
  refine Selected.read d hs (size := 64) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  apply Fx.Sets.setTOP
  refine Fx.Uniform.thenSets ?_ (fun v => ?_)
  · exact Fx.Uniform.value (v := (0 : BitVec 16)) (fun _ => rfl)
  refine (Fx.Uniform.tag v).thenSets (fun _ => ?_)
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcCvtPs 64 (by decide) _ _ _).bind (fun _ => ?_)
  exact Fx.Uniform.writeMMX _ _

theorem fc2D_10 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.CVTPS2PI_MMXq_XMMq (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.CVTPS2PI_MMXq_XMMq
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply Selected.checkPending d
  apply reg op d
  apply Fx.Sets.setTOP
  refine Fx.Uniform.thenSets ?_ (fun v => ?_)
  · exact Fx.Uniform.value (v := (0 : BitVec 16)) (fun _ => rfl)
  refine (Fx.Uniform.tag v).thenSets (fun _ => ?_)
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcCvtPs 128 (by decide) _ _ _).bind (fun _ => ?_)
  exact Fx.Uniform.writeMMX _ _

theorem fc2D_11 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.CVTPD2PI_MMXq_MEMpd (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.CVTPD2PI_MMXq_MEMpd
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply Selected.checkPending d
  refine Selected.read d hs (size := 128) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  apply Fx.Sets.setTOP
  refine Fx.Uniform.thenSets ?_ (fun v => ?_)
  · exact Fx.Uniform.value (v := (0 : BitVec 16)) (fun _ => rfl)
  refine (Fx.Uniform.tag v).thenSets (fun _ => ?_)
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcCvtPd _ _ _).bind (fun _ => ?_)
  exact Fx.Uniform.writeMMX _ _

theorem fc2D_12 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.CVTPD2PI_MMXq_XMMpd (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.CVTPD2PI_MMXq_XMMpd
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply Selected.checkPending d
  apply reg op d
  apply Fx.Sets.setTOP
  refine Fx.Uniform.thenSets ?_ (fun v => ?_)
  · exact Fx.Uniform.value (v := (0 : BitVec 16)) (fun _ => rfl)
  refine (Fx.Uniform.tag v).thenSets (fun _ => ?_)
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  refine (Fx.Uniform.fcCvtPd _ _ _).bind (fun _ => ?_)
  exact Fx.Uniform.writeMMX _ _

theorem fc2E_1 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.UCOMISS_XMMss_MEMss (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.UCOMISS_XMMss_MEMss
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 32) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  exact Fx.Uniform.fcUcomis 32 (by decide) _ _ _ _

theorem fc2E_2 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.UCOMISS_XMMss_XMMss (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.UCOMISS_XMMss_XMMss
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 32 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  exact Fx.Uniform.fcUcomis 32 (by decide) _ _ _ _

theorem fc2E_3 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.UCOMISD_XMMsd_MEMsd (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.UCOMISD_XMMsd_MEMsd
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 64) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  exact Fx.Uniform.fcUcomis 64 (by decide) _ _ _ _

theorem fc2E_4 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.UCOMISD_XMMsd_XMMsd (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.UCOMISD_XMMsd_XMMsd
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 64 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  exact Fx.Uniform.fcUcomis 64 (by decide) _ _ _ _

theorem fc2F_1 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.COMISS_XMMss_MEMss (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.COMISS_XMMss_MEMss
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 32) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  exact Fx.Uniform.fcComis 32 (by decide) _ _ _ _

theorem fc2F_2 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.COMISS_XMMss_XMMss (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.COMISS_XMMss_XMMss
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 32 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  exact Fx.Uniform.fcComis 32 (by decide) _ _ _ _

theorem fc2F_3 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (m : BitVec 2) (r rm : BitVec 3) (md : m ≠ 3) :
    Selected op k (Instructions.COMISD_XMMsd_MEMsd (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.COMISD_XMMsd_MEMsd
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine Selected.read d hs (size := 64) (by unfold UserAccess.Width; decide) _ (fun _ => ?_)
  apply Loaded.sets d canon
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  exact Fx.Uniform.fcComis 64 (by decide) _ _ _ _

theorem fc2F_4 (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (m : BitVec 2) (r rm : BitVec 3) (md : m = 3) :
    Selected op k (Instructions.COMISD_XMMsd_XMMsd (BitVec.add ip 2#64) c m r rm) := by
  subst md
  unfold Instructions.COMISD_XMMsd_XMMsd
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun _ => ?_)
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 64 (by decide) (by decide) (fun _ => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply reg op d
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  exact Fx.Uniform.fcComis 64 (by decide) _ _ _ _

end FxMove
end Kernel.Proofs.Direct.UserInstr
