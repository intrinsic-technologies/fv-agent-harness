import Kernel.Proofs.UserAccessMoves
import Kernel.Proofs.UserInstrOperandState
import Kernel.Proofs.PrepCopySimdDecode
import Kernel.Proofs.FxStateUserInstrRead
import Kernel.Proofs.FxStateUserInstrSuccess
import Kernel.Proofs.FxStateUserInstrVector
import X86Proofs.Instructions.Pand.Operation
import X86Proofs.Instructions.Pandn.Operation
import X86Proofs.Instructions.Por.Operation
import X86Proofs.Instructions.Pxor.Operation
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

theorem logicAndPsReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.ANDPS_XMMxud_XMMxud (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.ANDPS_XMMxud_XMMxud
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (vpand_operation 32 (by decide) _ _)) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem logicAndPsMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.ANDPS_XMMxud_MEMxud (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.ANDPS_XMMxud_MEMxud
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
  refine Fx.Uniform.bind (Fx.Uniform.lift (vpand_operation 32 (by decide) _ _)) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem logicAndPdReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.ANDPD_XMMxuq_XMMxuq (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.ANDPD_XMMxuq_XMMxuq
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (vpand_operation 64 (by decide) _ _)) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem logicAndPdMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.ANDPD_XMMxuq_MEMxuq (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.ANDPD_XMMxuq_MEMxuq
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
  refine Fx.Uniform.bind (Fx.Uniform.lift (vpand_operation 64 (by decide) _ _)) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem logicAndnPsReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.ANDNPS_XMMxud_XMMxud (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.ANDNPS_XMMxud_XMMxud
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (vpandn_operation 32 (by decide) _ _)) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem logicAndnPsMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.ANDNPS_XMMxud_MEMxud (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.ANDNPS_XMMxud_MEMxud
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
  refine Fx.Uniform.bind (Fx.Uniform.lift (vpandn_operation 32 (by decide) _ _)) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem logicAndnPdReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.ANDNPD_XMMxuq_XMMxuq (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.ANDNPD_XMMxuq_XMMxuq
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (vpandn_operation 64 (by decide) _ _)) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem logicAndnPdMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.ANDNPD_XMMxuq_MEMxuq (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.ANDNPD_XMMxuq_MEMxuq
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
  refine Fx.Uniform.bind (Fx.Uniform.lift (vpandn_operation 64 (by decide) _ _)) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem logicOrPsReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.ORPS_XMMxud_XMMxud (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.ORPS_XMMxud_XMMxud
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (vpor_operation 32 (by decide) _ _)) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem logicOrPsMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.ORPS_XMMxud_MEMxud (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.ORPS_XMMxud_MEMxud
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
  refine Fx.Uniform.bind (Fx.Uniform.lift (vpor_operation 32 (by decide) _ _)) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem logicOrPdReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.ORPD_XMMxuq_XMMxuq (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.ORPD_XMMxuq_XMMxuq
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (vpor_operation 64 (by decide) _ _)) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem logicOrPdMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.ORPD_XMMxuq_MEMxuq (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.ORPD_XMMxuq_MEMxuq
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
  refine Fx.Uniform.bind (Fx.Uniform.lift (vpor_operation 64 (by decide) _ _)) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem logicXorPsReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.XORPS_XMMxud_XMMxud (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.XORPS_XMMxud_XMMxud
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (pxor_operation _ _)) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem logicXorPsMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.XORPS_XMMxud_MEMxud (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.XORPS_XMMxud_MEMxud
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
  refine Fx.Uniform.bind (Fx.Uniform.lift (pxor_operation _ _)) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem logicXorPdReg (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.XORPD_XMMxuq_XMMxuq (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.XORPD_XMMxuq_XMMxuq
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun _ => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift (pxor_operation _ _)) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

theorem logicXorPdMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.XORPD_XMMxuq_MEMxuq (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.XORPD_XMMxuq_MEMxuq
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
  refine Fx.Uniform.bind (Fx.Uniform.lift (pxor_operation _ _)) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _

end Kernel.Proofs.Direct.UserInstr.FxMove
