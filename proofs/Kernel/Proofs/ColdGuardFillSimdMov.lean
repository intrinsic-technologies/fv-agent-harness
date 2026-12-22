import Kernel.Proofs.ColdGuardFillSimdExtra
import Kernel.Proofs.ColdGuardFillSimdRegisters
import Kernel.Proofs.PrepCopySimdMemory
import X86Proofs.Instructions.Movd.Operation
import X86Proofs.Instructions.Mov.Operation

namespace Kernel.Proofs.Direct.UserInstr.Packed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
open Fx (Sets Uniform)
open FxMove (Selected Advanced)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

variable {s : BusCpu} {c : Instruction_Context}

theorem movq_xx (legacy : Prefix.Legacy s c) (ip : Addr) (r rm : BitVec 3) :
    Sets ip (Instructions.MOVQ_XMMdq_XMMq_0FD6 ip c 3 r rm) := by
  unfold Instructions.MOVQ_XMMdq_XMMq_0FD6
  rw [legacy.1.1.2.2.1,legacy.1.1.2.2.2.1]
  refine (Uniform.readXMM (dest c r) 128 (by decide) (by decide)).thenSets (fun v => ?_)
  iterate 3 apply reject
  apply cr4
  apply cr0
  refine (Sets.next ip).thenUniform (fun _ => ?_)
  refine (Uniform.lift (mov_wdq_operation 64 128 128 (by decide) (by decide)
    (by decide) v)).bind (fun w => ?_)
  exact (Uniform.lift (calculateRM_run_of_mod3 rm c legacy.1.1.2.2.2.1)).bind
    (fun dst => Uniform.writeXMM dst w)

theorem movdq2q (legacy : Prefix.Legacy s c) (ip : Addr) (r rm : BitVec 3) :
    Sets ip (Instructions.MOVDQ2Q_MMXq_XMMq ip c 3 r rm) := by
  unfold Instructions.MOVDQ2Q_MMXq_XMMq
  refine (Uniform.lift (calculateRM_run_of_mod3 rm c legacy.1.1.2.2.2.1)).thenSets (fun t => ?_)
  refine (Uniform.readXMM t 64 (by decide) (by decide)).thenSets (fun v => ?_)
  apply reject
  apply cr4
  apply cr0
  refine Uniform.checkPending.thenSets (fun _ => ?_)
  apply Sets.setTOP
  refine (Sets.next ip).thenUniform (fun _ => ?_)
  refine (Uniform.lift (mov_operation_except 64 v)).bind (fun w => ?_)
  exact (Uniform.writeMMX r w).bind (fun _ => Uniform.tagZero)

theorem movq2dq (legacy : Prefix.Legacy s c) (ip : Addr) (r rm : BitVec 3) :
    Sets ip (Instructions.MOVQ2DQ_XMMdq_MMXq ip c r rm) := by
  unfold Instructions.MOVQ2DQ_XMMdq_MMXq
  rw [legacy.1.1.2.2.1,legacy.1.1.2.2.2.1]
  refine (Uniform.readMMX rm).thenSets (fun v => ?_)
  apply reject
  apply cr4
  apply cr0
  refine Uniform.checkPending.thenSets (fun _ => ?_)
  apply Sets.setTOP
  refine (Sets.next ip).thenUniform (fun _ => ?_)
  refine (Uniform.lift (mov_operation_except 64 (Runtime.BitSlice.get v 0 64))).bind (fun w => ?_)
  exact (Uniform.writeXMM64 (dest c r) w).bind (fun _ => Uniform.tagZero)

theorem selectD6 (c : Instruction_Context) (b : BitVec 8) :
    (Select_Legacy_1_Opcode_D6 c true true b = .ok 1 ∧ b.extractLsb' 6 2 ≠ 3) ∨
    (Select_Legacy_1_Opcode_D6 c true true b = .ok 2 ∧ b.extractLsb' 6 2 = 3) ∨
    (Select_Legacy_1_Opcode_D6 c true true b = .ok 3 ∧ b.extractLsb' 6 2 = 3) ∨
    Select_Legacy_1_Opcode_D6 c true true b = .ok 4 ∨
    Select_Legacy_1_Opcode_D6 c true true b = .ok 0 := by
  by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
    simp [Select_Legacy_1_Opcode_D6,x86_runtime,pure,Except.pure,md,osz,HAnd.hAnd,AndOp.and,strictAnd]
  all_goals grind

variable [inst : Bindings] {i : Fin 16} {ip : Addr} {n j k : Nat} {keep : Bool}

theorem movq_store (op : Opcode i s true c ip 0xd6 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (m : BitVec 2) (r rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.MOVQ_MEMq_XMMq_0FD6_1 (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MOVQ_MEMq_XMMq_0FD6_1
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  iterate 3 apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply Selected.next
  apply Advanced.lift (mov_wdq_operation 64 128 64 (by decide) (by decide) (by decide) src)
  exact Advanced.store d hs canon (size := 64) (by unfold UserAccess.Width; decide) _ _ _

theorem replayD6 (op : Opcode i s true c ip 0xd6 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  rcases extraMod op d (.inl rfl) with done | ⟨b,k,read⟩
  · exact done
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcodeD6 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_D6
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply sse2_step d
  rcases selectD6 c b with ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | sel | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (movq_store op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    apply Selected.unit
    apply FxMove.reg op d
    have h : Runtime.sliceInclusive b 7 6 = 3 := md
    rw [h]
    exact movq_xx op.legacy _ _ _
  · apply Selected.lift sel
    apply Selected.add 2
    apply Selected.unit
    apply FxMove.reg op d
    have h : Runtime.sliceInclusive b 7 6 = 3 := md
    rw [h]
    exact movdq2q op.legacy _ _ _
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (FxMove.reg op d (movq2dq op.legacy _ _ _))
  · apply Selected.lift sel
    iterate 3
      apply Selected.mode d
      apply Selected.branch d
    exact FxMove.gap op "unselected instruction form" (by decide +kernel)

end Kernel.Proofs.Direct.UserInstr.Packed
