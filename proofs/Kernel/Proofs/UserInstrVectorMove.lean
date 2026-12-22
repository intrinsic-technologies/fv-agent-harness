import Kernel.Proofs.UserAccessMoves
import Kernel.Proofs.UserInstrOperandState
import Kernel.Proofs.PrepCopySimd2B
import Kernel.Proofs.PrepCopySimdMmx
import Kernel.Proofs.FxStateUserInstrRead
import Kernel.Proofs.FxStateUserInstrSuccess
import Kernel.Proofs.FxStateUserInstrVector
import Kernel.Proofs.ColdGuardFillSimdTags
import X86Proofs.Step.Decode.Legacy1Opcode6E
import X86Proofs.Step.Decode.Legacy1Opcode7E
import X86Proofs.Instructions.Movd.Operation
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

section helpers
variable {op : Opcode i s true c ip x n j keep}

theorem vmGpr (d : DecoderState inst i s) (r : BitVec 5) (N : Int) (lo : 0 ≤ N) (hi : N ≤ 64)
    {f : BitVec N.toNat → Fx.Action Unit} (cont : ∀ v, Selected op k (f v)) :
    Selected op k (Read_GPR r N >>= f) := by
  refine Selected.step (s.GPR[gprIndex r].setWidth N.toNat) ?_ (cont _)
  intro z v
  rw [readGPR_run _ _ _ lo hi (d.mode.after v k),v.gpr k]

omit inst in
theorem vmWriteGPR (r : BitVec 5) (N : Int) (hN : N = 8 ∨ N = 16 ∨ N = 32 ∨ N = 64)
    (v : BitVec N.toNat) : Fx.Uniform (Write_GPR (size := N) r v) := by
  intro s h
  refine ⟨_,_,.done () (t := {s with
    GPR := Vector.set s.GPR (gprIndex r) (mergeGPR N.toNat v s.GPR[gprIndex r])})
    ⟨rfl,rfl,.refl _,id⟩,?_⟩
  intro z
  exact writeGPR_run (Fx.overlay s z) r N hN v (h.mode.of_cs_lma_eq rfl rfl)

theorem vmStored (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    {target : Addr} (canon : Canonical target) : Stored op k target := by
  intro ops confined run
  let t : BusCpu := {UserAccess.afterStore (prepared s k target) ops with FP87_Tag_Word := 0}
  refine Fx.success_replay op d t ⟨t.oracle,["store"],ops⟩ (.refl _) id confined canon ?_
  intro z v
  rw [run z v]
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

end helpers

set_option hygiene false in
local macro "vm_sets_mmx" e:num m:num r:num : tactic => `(tactic| (
  apply Fx.Sets.setTOP
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift
    (mov_wdq_operation $e $m $r (by decide) (by decide) (by decide) _)) fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.writeMMX _ _) fun _ => ?_
  exact Fx.Uniform.tagZero))

set_option hygiene false in
local macro "vm_sets_xmm" e:num m:num : tactic => `(tactic| (
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift
    (mov_wdq_operation $e $m 128 (by decide) (by decide) (by decide) _)) fun _ => ?_
  exact Fx.Uniform.writeXMM _ _))

set_option hygiene false in
local macro "vm_sets_gprm" e:num m:num r:num : tactic => `(tactic| (
  apply Fx.Sets.setTOP
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift
    (mov_wdq_operation $e $m $r (by decide) (by decide) (by decide) _)) fun _ => ?_
  refine Fx.Uniform.bind (vmWriteGPR _ $r (by decide) _) fun _ => ?_
  exact Fx.Uniform.tagZero))

set_option hygiene false in
local macro "vm_sets_gprx" e:num m:num r:num : tactic => `(tactic| (
  refine (Fx.Sets.next _).thenUniform fun _ => ?_
  refine Fx.Uniform.bind (Fx.Uniform.lift
    (mov_wdq_operation $e $m $r (by decide) (by decide) (by decide) _)) fun _ => ?_
  exact vmWriteGPR _ $r (by decide) _))

theorem vmMovdMmxGpr (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (reg rm : BitVec 3) :
    Selected op k (Instructions.MOVD_MMXq_GPR32_0 (BitVec.add ip 2#64) c reg rm) := by
  unfold Instructions.MOVD_MMXq_GPR32_0
  refine vmGpr d _ 32 (by decide) (by decide) fun src => ?_
  repeat apply Selected.branch d
  apply Selected.cr0 d
  apply Selected.checkPending d
  refine FxMove.reg op d ?_
  vm_sets_mmx 32 32 64

theorem vmMovqMmxGpr (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (reg rm : BitVec 3) :
    Selected op k (Instructions.MOVQ_MMXq_GPR64 (BitVec.add ip 2#64) c reg rm) := by
  unfold Instructions.MOVQ_MMXq_GPR64
  refine vmGpr d _ 64 (by decide) (by decide) fun src => ?_
  repeat apply Selected.branch d
  apply Selected.cr0 d
  apply Selected.checkPending d
  refine FxMove.reg op d ?_
  vm_sets_mmx 64 64 64

theorem vmMovdXmmGpr (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (reg rm : BitVec 3) :
    Selected op k (Instructions.MOVD_XMMdq_GPR32_0 (BitVec.add ip 2#64) c reg rm) := by
  unfold Instructions.MOVD_XMMdq_GPR32_0
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine vmGpr d _ 32 (by decide) (by decide) fun src => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  vm_sets_xmm 32 32

theorem vmMovqXmmGpr (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (reg rm : BitVec 3) :
    Selected op k (Instructions.MOVQ_XMMdq_GPR64 (BitVec.add ip 2#64) c reg rm) := by
  unfold Instructions.MOVQ_XMMdq_GPR64
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine vmGpr d _ 64 (by decide) (by decide) fun src => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  vm_sets_xmm 64 64

theorem vmMovdMmxMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.MOVD_MMXq_MEMd_0 (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.MOVD_MMXq_MEMd_0
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr0 d
  apply Selected.checkPending d
  intro decode
  refine Fx.Selected.read (op := op) (N := 32) decode d hs (by unfold UserAccess.Width; decide) canon
    fun _ => ?_
  vm_sets_mmx 32 32 64

theorem vmMovqMmxMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.MOVQ_MMXq_MEMq_0F6E (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.MOVQ_MMXq_MEMq_0F6E
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr0 d
  apply Selected.checkPending d
  intro decode
  refine Fx.Selected.read (op := op) (N := 64) decode d hs (by unfold UserAccess.Width; decide) canon
    fun _ => ?_
  vm_sets_mmx 64 64 64

theorem vmMovdXmmMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.MOVD_XMMdq_MEMd_1 (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.MOVD_XMMdq_MEMd_1
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  intro decode
  refine Fx.Selected.read (op := op) (N := 32) decode d hs (by unfold UserAccess.Width; decide) canon
    fun _ => ?_
  vm_sets_xmm 32 32

theorem vmMovqXmmMem (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.MOVQ_XMMdq_MEMq_0F6E_0 (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.MOVQ_XMMdq_MEMq_0F6E_0
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  intro decode
  refine Fx.Selected.read (op := op) (N := 64) decode d hs (by unfold UserAccess.Width; decide) canon
    fun _ => ?_
  vm_sets_xmm 64 64

theorem vmMovqXmmMemF3 (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.MOVQ_XMMdq_MEMq_0F7E_1 (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.MOVQ_XMMdq_MEMq_0F7E_1
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  intro decode
  refine Fx.Selected.read (op := op) (N := 64) decode d hs (by unfold UserAccess.Width; decide) canon
    fun _ => ?_
  vm_sets_xmm 64 64

theorem vmMovqXmmXmm (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (m : BitVec 2) (reg rm : BitVec 3) (hm : m = 3) :
    Selected op k (Instructions.MOVQ_XMMdq_XMMq_0F7E (BitVec.add ip 2#64) c m reg rm) := by
  subst hm
  unfold Instructions.MOVQ_XMMdq_XMMq_0F7E
  rw [op.legacy.1.1.2.2.1,op.legacy.1.1.2.2.2.1]
  apply Selected.lift (calculateRM_run_of_mod3 rm c op.legacy.1.1.2.2.2.1)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun src => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  vm_sets_xmm 64 128

theorem vmMovdGprMmx (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (reg rm : BitVec 3) :
    Selected op k (Instructions.MOVD_GPR32_MMXd_0 (BitVec.add ip 2#64) c reg rm) := by
  unfold Instructions.MOVD_GPR32_MMXd_0
  refine Selected.mmx _ fun src => ?_
  repeat apply Selected.branch d
  apply Selected.cr0 d
  apply Selected.checkPending d
  refine FxMove.reg op d ?_
  vm_sets_gprm 32 64 32

theorem vmMovqGprMmx (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (reg rm : BitVec 3) :
    Selected op k (Instructions.MOVQ_GPR64_MMXq (BitVec.add ip 2#64) c reg rm) := by
  unfold Instructions.MOVQ_GPR64_MMXq
  refine Selected.mmx _ fun src => ?_
  repeat apply Selected.branch d
  apply Selected.cr0 d
  apply Selected.checkPending d
  refine FxMove.reg op d ?_
  vm_sets_gprm 64 64 64

theorem vmMovdGprXmm (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (reg rm : BitVec 3) :
    Selected op k (Instructions.MOVD_GPR32_XMMd_0 (BitVec.add ip 2#64) c reg rm) := by
  unfold Instructions.MOVD_GPR32_XMMd_0
  refine Selected.xmm d _ 128 (by decide) (by decide) fun src => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  vm_sets_gprx 32 128 32

theorem vmMovqGprXmm (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (reg rm : BitVec 3) :
    Selected op k (Instructions.MOVQ_GPR64_XMMq (BitVec.add ip 2#64) c reg rm) := by
  unfold Instructions.MOVQ_GPR64_XMMq
  refine Selected.xmm d _ 128 (by decide) (by decide) fun src => ?_
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  refine FxMove.reg op d ?_
  vm_sets_gprx 64 128 64

theorem vmMovdMemMmx (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.MOVD_MEMd_MMXd_0 (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.MOVD_MEMd_MMXd_0
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.mmx _ fun src => ?_
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr0 d
  apply Selected.pending d
  apply Tops.next
  apply Tagged.lift (mov_wdq_operation 32 64 32 (by decide) (by decide) (by decide) _)
  exact Tagged.access d hs (size := 32) (by unfold UserAccess.Width; decide) _ _ _
    (vmStored op d canon)

theorem vmMovqMemMmx (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.MOVQ_MEMq_MMXq_0F7E (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.MOVQ_MEMq_MMXq_0F7E
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.mmx _ fun src => ?_
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr0 d
  apply Selected.pending d
  apply Tops.next
  apply Tagged.lift (mov_wdq_operation 64 64 64 (by decide) (by decide) (by decide) _)
  exact Tagged.access d hs (size := 64) (by unfold UserAccess.Width; decide) _ _ _
    (vmStored op d canon)

theorem vmMovdMemXmm (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.MOVD_MEMd_XMMd_1 (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.MOVD_MEMd_XMMd_1
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun src => ?_
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply Selected.next
  apply Advanced.lift (mov_wdq_operation 32 128 32 (by decide) (by decide) (by decide) _)
  exact Advanced.store d hs canon (size := 32) (by unfold UserAccess.Width; decide) _ _ _

theorem vmMovqMemXmm (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (reg rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.MOVQ_MEMq_XMMq_0F7E_0 (BitVec.add ip 2#64) c m reg rm) := by
  unfold Instructions.MOVQ_MEMq_XMMq_0F7E_0
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) fun src => ?_
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  repeat apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply Selected.next
  apply Advanced.lift (mov_wdq_operation 64 128 64 (by decide) (by decide) (by decide) _)
  exact Advanced.store d hs canon (size := 64) (by unfold UserAccess.Width; decide) _ _ _

end Kernel.Proofs.Direct.UserInstr.FxMove
