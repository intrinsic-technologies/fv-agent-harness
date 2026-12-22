import Kernel.Proofs.UserInstrFloatArithmeticOps
import Kernel.Proofs.PrepCopySimdDecode
import Kernel.Proofs.FxStateUserInstrRead
import Kernel.Proofs.FxStateUserInstrSuccess
import Kernel.Proofs.FxStateUserInstrVector
import X86Proofs.Instructions.Xorps.Form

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

theorem faAddPsReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.ADDPS_XMMps_XMMps (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.ADDPS_XMMps_XMMps
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faADDP 32 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faAddPsMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.ADDPS_XMMps_MEMps (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.ADDPS_XMMps_MEMps
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  intro decode
  refine Fx.Selected.read (op := op) (N := 128) decode d hs (by unfold UserAccess.Width; decide)
    canon fun _ => ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faADDP 32 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faAddPdReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.ADDPD_XMMpd_XMMpd (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.ADDPD_XMMpd_XMMpd
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faADDP 64 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faAddPdMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.ADDPD_XMMpd_MEMpd (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.ADDPD_XMMpd_MEMpd
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  intro decode
  refine Fx.Selected.read (op := op) (N := 128) decode d hs (by unfold UserAccess.Width; decide)
    canon fun _ => ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faADDP 64 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faAddSsReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.ADDSS_XMMss_XMMss (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.ADDSS_XMMss_XMMss
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 32 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faADDS 32 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faAddSsMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.ADDSS_XMMss_MEMss (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.ADDSS_XMMss_MEMss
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
  refine Fx.Uniform.bind (Fx.Uniform.faADDS 32 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faAddSdReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.ADDSD_XMMsd_XMMsd (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.ADDSD_XMMsd_XMMsd
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 64 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faADDS 64 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faAddSdMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.ADDSD_XMMsd_MEMsd (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.ADDSD_XMMsd_MEMsd
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  intro decode
  refine Fx.Selected.read (op := op) (N := 64) decode d hs (by unfold UserAccess.Width; decide)
    canon fun _ => ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faADDS 64 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faMulPsReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.MULPS_XMMps_XMMps (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.MULPS_XMMps_XMMps
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faMULP 32 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faMulPsMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.MULPS_XMMps_MEMps (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.MULPS_XMMps_MEMps
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  intro decode
  refine Fx.Selected.read (op := op) (N := 128) decode d hs (by unfold UserAccess.Width; decide)
    canon fun _ => ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faMULP 32 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faMulPdReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.MULPD_XMMpd_XMMpd (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.MULPD_XMMpd_XMMpd
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faMULP 64 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faMulPdMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.MULPD_XMMpd_MEMpd (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.MULPD_XMMpd_MEMpd
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  intro decode
  refine Fx.Selected.read (op := op) (N := 128) decode d hs (by unfold UserAccess.Width; decide)
    canon fun _ => ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faMULP 64 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faMulSsReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.MULSS_XMMss_XMMss (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.MULSS_XMMss_XMMss
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 32 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faMULS 32 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faMulSsMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.MULSS_XMMss_MEMss (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.MULSS_XMMss_MEMss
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
  refine Fx.Uniform.bind (Fx.Uniform.faMULS 32 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faMulSdReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.MULSD_XMMsd_XMMsd (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.MULSD_XMMsd_XMMsd
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 64 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faMULS 64 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faMulSdMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.MULSD_XMMsd_MEMsd (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.MULSD_XMMsd_MEMsd
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  intro decode
  refine Fx.Selected.read (op := op) (N := 64) decode d hs (by unfold UserAccess.Width; decide)
    canon fun _ => ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faMULS 64 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faSubPsReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.SUBPS_XMMps_XMMps (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.SUBPS_XMMps_XMMps
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faSUBP 32 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faSubPsMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.SUBPS_XMMps_MEMps (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.SUBPS_XMMps_MEMps
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  intro decode
  refine Fx.Selected.read (op := op) (N := 128) decode d hs (by unfold UserAccess.Width; decide)
    canon fun _ => ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faSUBP 32 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faSubPdReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.SUBPD_XMMpd_XMMpd (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.SUBPD_XMMpd_XMMpd
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faSUBP 64 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faSubPdMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.SUBPD_XMMpd_MEMpd (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.SUBPD_XMMpd_MEMpd
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  intro decode
  refine Fx.Selected.read (op := op) (N := 128) decode d hs (by unfold UserAccess.Width; decide)
    canon fun _ => ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faSUBP 64 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faSubSsReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.SUBSS_XMMss_XMMss (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.SUBSS_XMMss_XMMss
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 32 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faSUBS 32 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faSubSsMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.SUBSS_XMMss_MEMss (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.SUBSS_XMMss_MEMss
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
  refine Fx.Uniform.bind (Fx.Uniform.faSUBS 32 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faSubSdReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.SUBSD_XMMsd_XMMsd (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.SUBSD_XMMsd_XMMsd
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 64 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faSUBS 64 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faSubSdMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.SUBSD_XMMsd_MEMsd (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.SUBSD_XMMsd_MEMsd
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  intro decode
  refine Fx.Selected.read (op := op) (N := 64) decode d hs (by unfold UserAccess.Width; decide)
    canon fun _ => ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faSUBS 64 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faDivPsReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.DIVPS_XMMps_XMMps (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.DIVPS_XMMps_XMMps
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faDIVP 32 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faDivPsMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.DIVPS_XMMps_MEMps (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.DIVPS_XMMps_MEMps
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  intro decode
  refine Fx.Selected.read (op := op) (N := 128) decode d hs (by unfold UserAccess.Width; decide)
    canon fun _ => ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faDIVP 32 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faDivPdReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.DIVPD_XMMpd_XMMpd (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.DIVPD_XMMpd_XMMpd
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faDIVP 64 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faDivPdMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.DIVPD_XMMpd_MEMpd (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.DIVPD_XMMpd_MEMpd
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  intro decode
  refine Fx.Selected.read (op := op) (N := 128) decode d hs (by unfold UserAccess.Width; decide)
    canon fun _ => ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faDIVP 64 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faDivSsReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.DIVSS_XMMss_XMMss (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.DIVSS_XMMss_XMMss
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 32 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faDIVS 32 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faDivSsMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.DIVSS_XMMss_MEMss (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.DIVSS_XMMss_MEMss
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
  refine Fx.Uniform.bind (Fx.Uniform.faDIVS 32 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faDivSdReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.DIVSD_XMMsd_XMMsd (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.DIVSD_XMMsd_XMMsd
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 64 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faDIVS 64 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faDivSdMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.DIVSD_XMMsd_MEMsd (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.DIVSD_XMMsd_MEMsd
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  intro decode
  refine Fx.Selected.read (op := op) (N := 64) decode d hs (by unfold UserAccess.Width; decide)
    canon fun _ => ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faDIVS 64 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faSqrtPsReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.SQRTPS_XMMps_XMMps (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.SQRTPS_XMMps_XMMps
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faSQRTP 32 (by decide) _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faSqrtPsMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.SQRTPS_XMMps_MEMps (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.SQRTPS_XMMps_MEMps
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
  refine Fx.Uniform.bind (Fx.Uniform.faSQRTP 32 (by decide) _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faSqrtPdReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.SQRTPD_XMMpd_XMMpd (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.SQRTPD_XMMpd_XMMpd
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faSQRTP 64 (by decide) _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faSqrtPdMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.SQRTPD_XMMpd_MEMpd (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.SQRTPD_XMMpd_MEMpd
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
  refine Fx.Uniform.bind (Fx.Uniform.faSQRTP 64 (by decide) _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faSqrtSsReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.SQRTSS_XMMss_XMMss (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.SQRTSS_XMMss_XMMss
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 32 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faSQRTS 32 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faSqrtSsMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.SQRTSS_XMMss_MEMss (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.SQRTSS_XMMss_MEMss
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
  refine Fx.Uniform.bind (Fx.Uniform.faSQRTS 32 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faSqrtSdReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.SQRTSD_XMMsd_XMMsd (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.SQRTSD_XMMsd_XMMsd
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 64 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faSQRTS 64 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem faSqrtSdMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.SQRTSD_XMMsd_MEMsd (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.SQRTSD_XMMsd_MEMsd
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  intro decode
  refine Fx.Selected.read (op := op) (N := 64) decode d hs (by unfold UserAccess.Width; decide)
    canon fun _ => ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.faSQRTS 64 (by decide) _ _ _ _) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

end Kernel.Proofs.Direct.UserInstr.FxMove
