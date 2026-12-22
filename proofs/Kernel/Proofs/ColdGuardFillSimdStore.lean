import Kernel.Proofs.ColdGuardFillSimdExtra
import Kernel.Proofs.ColdGuardFillSimdFeatures
import Kernel.Proofs.PrepCopySimdMmx
import Kernel.Proofs.FxStateUserInstrSuccess
import X86Proofs.Instructions.Mov.Operation

namespace Kernel.Proofs.Direct.UserInstr.Packed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
open FxMove (Selected Advanced Tops Tagged)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

theorem selectE7 (c : Instruction_Context) (b : BitVec 8) (mm : Bool) :
    (Select_Legacy_1_Opcode_E7 c true mm true b = .ok 1 ∧ b.extractLsb' 6 2 ≠ 3) ∨
    (Select_Legacy_1_Opcode_E7 c true mm true b = .ok 2 ∧ b.extractLsb' 6 2 ≠ 3) ∨
    Select_Legacy_1_Opcode_E7 c true mm true b = .ok (-2) ∨
    Select_Legacy_1_Opcode_E7 c true mm true b = .ok 0 := by
  by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;> cases mm <;>
    simp [Select_Legacy_1_Opcode_E7,x86_runtime,pure,Except.pure,md,osz,HAnd.hAnd,AndOp.and,strictAnd]

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr}
  {c : Instruction_Context} {n j k : Nat} {keep : Bool}

theorem movntdq (op : Opcode i s true c ip 0xe7 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (m : BitVec 2) (r rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.MOVNTDQ_MEMdq_XMMdq (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MOVNTDQ_MEMdq_XMMdq
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  iterate 3 apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply Selected.next
  apply Advanced.lift (mov_operation_except 128 src)
  exact Advanced.store d hs canon (size := 128) (by unfold UserAccess.Width; decide) _ _ _

theorem movntq (op : Opcode i s true c ip 0xe7 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (m : BitVec 2) (r rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.MOVNTQ_MEMq_MMXq (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MOVNTQ_MEMq_MMXq
  refine Selected.address d hm (fun _ _ next _ _ l canon which => ?_)
  refine Selected.mmx r (fun src => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  iterate 4 apply Selected.branch d
  apply Selected.cr0 d
  apply Selected.pending d
  apply Tops.next
  apply Tagged.lift (mov_operation_except 64 (Runtime.BitSlice.get src 0 64))
  refine Tagged.access d hs (size := 64) (by unfold UserAccess.Width; decide) _ _ _ ?_
  intro ops confined run
  let t := {UserAccess.afterStore (FxMove.prepared s l next) ops with FP87_Tag_Word := 0}
  refine Fx.success_replay op d t ⟨t.oracle,["store"],ops⟩ (.refl _) id confined canon ?_
  intro z v
  rw [run z v]
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

theorem replayE7 (op : Opcode i s true c ip 0xe7 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  rcases extraMod op d (.inr (.inr rfl)) with done | ⟨b,k,read⟩
  · exact done
  obtain ⟨mm,hmm⟩ := Fx.mmx d k
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcodeE7 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_E7
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.step mm (fun z v => readCPUIDFeature_run (hmm z v))
  apply sse2_step d
  rcases selectE7 c b mm with ⟨sel,md⟩ | ⟨sel,md⟩ | sel | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (movntdq op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (movntq op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.unit
    exact Fx.mmxDisabled op k
  · apply Selected.lift sel
    iterate 3
      apply Selected.mode d
      apply Selected.branch d
    exact FxMove.gap op "unselected instruction form" (by decide +kernel)

end Kernel.Proofs.Direct.UserInstr.Packed
