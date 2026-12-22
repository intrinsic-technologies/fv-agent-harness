import Kernel.Proofs.UserInstrPackedShiftCore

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

theorem ps_PSLLW_MMXq_IMMb (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (rm : BitVec 3) : Selected op k (Instructions.PSLLW_MMXq_IMMb (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.PSLLW_MMXq_IMMb
  refine Selected.mmx rm fun src => ?_
  refine psImm d (BitVec.add ip 2#64) fun y l => ?_
  refine psSext y ?_
  repeat apply Selected.branch d
  apply Selected.cr0 d
  apply Selected.checkPending d
  refine psRegAt op d (psCanonical (op.low d)) ?_
  apply Fx.Sets.setTOP
  refine psLiftThen (v := BitVec.add (BitVec.add ip 2#64) 1#64) rfl ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (psll_mmx_imm_operation 16 (by decide) _ _)) fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.writeMMX _ _) fun _ => ?_
  exact Fx.Uniform.tagZero

theorem ps_PSLLW_XMMdq_IMMb (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.PSLLW_XMMdq_IMMb (BitVec.add ip 2#64) c m rm) := by
  unfold Instructions.PSLLW_XMMdq_IMMb
  refine Selected.rm hm ?_
  refine Selected.xmm d _ 128 (by decide) (by decide) fun src => ?_
  refine psImm d (BitVec.add ip 2#64) fun y l => ?_
  refine psSext y ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine psRegAt op d (psCanonical (op.low d)) ?_
  refine psLiftThen (v := BitVec.add (BitVec.add ip 2#64) 1#64) rfl ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (psll_imm_operation 16 (by decide) _ _)) fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (rm_eq op hm rm)) fun _ => ?_
  exact write op _ _

theorem ps_PSRLW_MMXq_IMMb (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (rm : BitVec 3) : Selected op k (Instructions.PSRLW_MMXq_IMMb (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.PSRLW_MMXq_IMMb
  refine Selected.mmx rm fun src => ?_
  refine psImm d (BitVec.add ip 2#64) fun y l => ?_
  refine psSext y ?_
  repeat apply Selected.branch d
  apply Selected.cr0 d
  apply Selected.checkPending d
  refine psRegAt op d (psCanonical (op.low d)) ?_
  apply Fx.Sets.setTOP
  refine psLiftThen (v := BitVec.add (BitVec.add ip 2#64) 1#64) rfl ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (psrl_mmx_imm_operation 16 (by decide) _ _)) fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.writeMMX _ _) fun _ => ?_
  exact Fx.Uniform.tagZero

theorem ps_PSRLW_XMMdq_IMMb (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.PSRLW_XMMdq_IMMb (BitVec.add ip 2#64) c m rm) := by
  unfold Instructions.PSRLW_XMMdq_IMMb
  refine Selected.rm hm ?_
  refine Selected.xmm d _ 128 (by decide) (by decide) fun src => ?_
  refine psImm d (BitVec.add ip 2#64) fun y l => ?_
  refine psSext y ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine psRegAt op d (psCanonical (op.low d)) ?_
  refine psLiftThen (v := BitVec.add (BitVec.add ip 2#64) 1#64) rfl ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (psrl_imm_operation 16 (by decide) _ _)) fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (rm_eq op hm rm)) fun _ => ?_
  exact write op _ _

theorem ps_PSRAW_MMXq_IMMb (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (rm : BitVec 3) : Selected op k (Instructions.PSRAW_MMXq_IMMb (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.PSRAW_MMXq_IMMb
  refine Selected.mmx rm fun src => ?_
  refine psImm d (BitVec.add ip 2#64) fun y l => ?_
  refine psSext y ?_
  repeat apply Selected.branch d
  apply Selected.cr0 d
  apply Selected.checkPending d
  refine psRegAt op d (psCanonical (op.low d)) ?_
  apply Fx.Sets.setTOP
  refine psLiftThen (v := BitVec.add (BitVec.add ip 2#64) 1#64) rfl ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (psra_mmx_imm_operation 16 (by decide) _ _)) fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.writeMMX _ _) fun _ => ?_
  exact Fx.Uniform.tagZero

theorem ps_PSRAW_XMMdq_IMMb (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.PSRAW_XMMdq_IMMb (BitVec.add ip 2#64) c m rm) := by
  unfold Instructions.PSRAW_XMMdq_IMMb
  refine Selected.rm hm ?_
  refine Selected.xmm d _ 128 (by decide) (by decide) fun src => ?_
  refine psImm d (BitVec.add ip 2#64) fun y l => ?_
  refine psSext y ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine psRegAt op d (psCanonical (op.low d)) ?_
  refine psLiftThen (v := BitVec.add (BitVec.add ip 2#64) 1#64) rfl ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (psra_imm_operation 16 (by decide) _ _)) fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (rm_eq op hm rm)) fun _ => ?_
  exact write op _ _

theorem ps_PSLLD_MMXq_IMMb (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (rm : BitVec 3) : Selected op k (Instructions.PSLLD_MMXq_IMMb (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.PSLLD_MMXq_IMMb
  refine Selected.mmx rm fun src => ?_
  refine psImm d (BitVec.add ip 2#64) fun y l => ?_
  refine psSext y ?_
  repeat apply Selected.branch d
  apply Selected.cr0 d
  apply Selected.checkPending d
  refine psRegAt op d (psCanonical (op.low d)) ?_
  apply Fx.Sets.setTOP
  refine psLiftThen (v := BitVec.add (BitVec.add ip 2#64) 1#64) rfl ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (psll_mmx_imm_operation 32 (by decide) _ _)) fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.writeMMX _ _) fun _ => ?_
  exact Fx.Uniform.tagZero

theorem ps_PSLLD_XMMdq_IMMb (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.PSLLD_XMMdq_IMMb (BitVec.add ip 2#64) c m rm) := by
  unfold Instructions.PSLLD_XMMdq_IMMb
  refine Selected.rm hm ?_
  refine Selected.xmm d _ 128 (by decide) (by decide) fun src => ?_
  refine psImm d (BitVec.add ip 2#64) fun y l => ?_
  refine psSext y ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine psRegAt op d (psCanonical (op.low d)) ?_
  refine psLiftThen (v := BitVec.add (BitVec.add ip 2#64) 1#64) rfl ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (psll_imm_operation 32 (by decide) _ _)) fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (rm_eq op hm rm)) fun _ => ?_
  exact write op _ _

theorem ps_PSRLD_MMXq_IMMb (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (rm : BitVec 3) : Selected op k (Instructions.PSRLD_MMXq_IMMb (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.PSRLD_MMXq_IMMb
  refine Selected.mmx rm fun src => ?_
  refine psImm d (BitVec.add ip 2#64) fun y l => ?_
  refine psSext y ?_
  repeat apply Selected.branch d
  apply Selected.cr0 d
  apply Selected.checkPending d
  refine psRegAt op d (psCanonical (op.low d)) ?_
  apply Fx.Sets.setTOP
  refine psLiftThen (v := BitVec.add (BitVec.add ip 2#64) 1#64) rfl ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (psrl_mmx_imm_operation 32 (by decide) _ _)) fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.writeMMX _ _) fun _ => ?_
  exact Fx.Uniform.tagZero

theorem ps_PSRLD_XMMdq_IMMb (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.PSRLD_XMMdq_IMMb (BitVec.add ip 2#64) c m rm) := by
  unfold Instructions.PSRLD_XMMdq_IMMb
  refine Selected.rm hm ?_
  refine Selected.xmm d _ 128 (by decide) (by decide) fun src => ?_
  refine psImm d (BitVec.add ip 2#64) fun y l => ?_
  refine psSext y ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine psRegAt op d (psCanonical (op.low d)) ?_
  refine psLiftThen (v := BitVec.add (BitVec.add ip 2#64) 1#64) rfl ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (psrl_imm_operation 32 (by decide) _ _)) fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (rm_eq op hm rm)) fun _ => ?_
  exact write op _ _

theorem ps_PSRAD_MMXq_IMMb (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (rm : BitVec 3) : Selected op k (Instructions.PSRAD_MMXq_IMMb (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.PSRAD_MMXq_IMMb
  refine Selected.mmx rm fun src => ?_
  refine psImm d (BitVec.add ip 2#64) fun y l => ?_
  refine psSext y ?_
  repeat apply Selected.branch d
  apply Selected.cr0 d
  apply Selected.checkPending d
  refine psRegAt op d (psCanonical (op.low d)) ?_
  apply Fx.Sets.setTOP
  refine psLiftThen (v := BitVec.add (BitVec.add ip 2#64) 1#64) rfl ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (psra_mmx_imm_operation 32 (by decide) _ _)) fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.writeMMX _ _) fun _ => ?_
  exact Fx.Uniform.tagZero

theorem ps_PSRAD_XMMdq_IMMb (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.PSRAD_XMMdq_IMMb (BitVec.add ip 2#64) c m rm) := by
  unfold Instructions.PSRAD_XMMdq_IMMb
  refine Selected.rm hm ?_
  refine Selected.xmm d _ 128 (by decide) (by decide) fun src => ?_
  refine psImm d (BitVec.add ip 2#64) fun y l => ?_
  refine psSext y ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine psRegAt op d (psCanonical (op.low d)) ?_
  refine psLiftThen (v := BitVec.add (BitVec.add ip 2#64) 1#64) rfl ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (psra_imm_operation 32 (by decide) _ _)) fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (rm_eq op hm rm)) fun _ => ?_
  exact write op _ _

theorem ps_PSLLQ_MMXq_IMMb (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (rm : BitVec 3) : Selected op k (Instructions.PSLLQ_MMXq_IMMb (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.PSLLQ_MMXq_IMMb
  refine Selected.mmx rm fun src => ?_
  refine psImm d (BitVec.add ip 2#64) fun y l => ?_
  refine psSext y ?_
  repeat apply Selected.branch d
  apply Selected.cr0 d
  apply Selected.checkPending d
  refine psRegAt op d (psCanonical (op.low d)) ?_
  apply Fx.Sets.setTOP
  refine psLiftThen (v := BitVec.add (BitVec.add ip 2#64) 1#64) rfl ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (psll_mmx_imm_operation 64 (by decide) _ _)) fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.writeMMX _ _) fun _ => ?_
  exact Fx.Uniform.tagZero

theorem ps_PSLLQ_XMMdq_IMMb (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.PSLLQ_XMMdq_IMMb (BitVec.add ip 2#64) c m rm) := by
  unfold Instructions.PSLLQ_XMMdq_IMMb
  refine Selected.rm hm ?_
  refine Selected.xmm d _ 128 (by decide) (by decide) fun src => ?_
  refine psImm d (BitVec.add ip 2#64) fun y l => ?_
  refine psSext y ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine psRegAt op d (psCanonical (op.low d)) ?_
  refine psLiftThen (v := BitVec.add (BitVec.add ip 2#64) 1#64) rfl ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (psll_imm_operation 64 (by decide) _ _)) fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (rm_eq op hm rm)) fun _ => ?_
  exact write op _ _

theorem ps_PSRLQ_MMXq_IMMb (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (rm : BitVec 3) : Selected op k (Instructions.PSRLQ_MMXq_IMMb (BitVec.add ip 2#64) c rm) := by
  unfold Instructions.PSRLQ_MMXq_IMMb
  refine Selected.mmx rm fun src => ?_
  refine psImm d (BitVec.add ip 2#64) fun y l => ?_
  refine psSext y ?_
  repeat apply Selected.branch d
  apply Selected.cr0 d
  apply Selected.checkPending d
  refine psRegAt op d (psCanonical (op.low d)) ?_
  apply Fx.Sets.setTOP
  refine psLiftThen (v := BitVec.add (BitVec.add ip 2#64) 1#64) rfl ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (psrl_mmx_imm_operation 64 (by decide) _ _)) fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.writeMMX _ _) fun _ => ?_
  exact Fx.Uniform.tagZero

theorem ps_PSRLQ_XMMdq_IMMb (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.PSRLQ_XMMdq_IMMb (BitVec.add ip 2#64) c m rm) := by
  unfold Instructions.PSRLQ_XMMdq_IMMb
  refine Selected.rm hm ?_
  refine Selected.xmm d _ 128 (by decide) (by decide) fun src => ?_
  refine psImm d (BitVec.add ip 2#64) fun y l => ?_
  refine psSext y ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine psRegAt op d (psCanonical (op.low d)) ?_
  refine psLiftThen (v := BitVec.add (BitVec.add ip 2#64) 1#64) rfl ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (psrl_imm_operation 64 (by decide) _ _)) fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (rm_eq op hm rm)) fun _ => ?_
  exact write op _ _

theorem ps_PSLLDQ_XMMdq_IMMb (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.PSLLDQ_XMMdq_IMMb (BitVec.add ip 2#64) c m rm) := by
  unfold Instructions.PSLLDQ_XMMdq_IMMb
  refine Selected.rm hm ?_
  refine Selected.xmm d _ 128 (by decide) (by decide) fun src => ?_
  refine psImm d (BitVec.add ip 2#64) fun y l => ?_
  refine psSext y ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine psRegAt op d (psCanonical (op.low d)) ?_
  refine psLiftThen (v := BitVec.add (BitVec.add ip 2#64) 1#64) rfl ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (pslldq_operation _ _)) fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (rm_eq op hm rm)) fun _ => ?_
  exact write op _ _

theorem ps_PSRLDQ_XMMdq_IMMb (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.PSRLDQ_XMMdq_IMMb (BitVec.add ip 2#64) c m rm) := by
  unfold Instructions.PSRLDQ_XMMdq_IMMb
  refine Selected.rm hm ?_
  refine Selected.xmm d _ 128 (by decide) (by decide) fun src => ?_
  refine psImm d (BitVec.add ip 2#64) fun y l => ?_
  refine psSext y ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine psRegAt op d (psCanonical (op.low d)) ?_
  refine psLiftThen (v := BitVec.add (BitVec.add ip 2#64) 1#64) rfl ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (psrldq_operation _ _)) fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (rm_eq op hm rm)) fun _ => ?_
  exact write op _ _

end Kernel.Proofs.Direct.UserInstr.FxMove
