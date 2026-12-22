import Kernel.Proofs.PrepCopySimdDecode
import Kernel.Proofs.PrepCopySimdMemory
import X86Proofs.Instructions.Mov.Operation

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

theorem storeNTpd (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (m : BitVec 2) (r rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.MOVNTPD_MEMdq_XMMpd (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MOVNTPD_MEMdq_XMMpd
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply Selected.next
  apply Advanced.lift (mov_operation_except 128 src)
  exact Advanced.store d hs canon (size := 128) (by unfold UserAccess.Width; decide) _ _ _

theorem storeNTps (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (m : BitVec 2) (r rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.MOVNTPS_MEMdq_XMMps (BitVec.add ip 2#64) c m r rm) := by
  unfold Instructions.MOVNTPS_MEMdq_XMMps
  refine Selected.address d hm (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply Selected.next
  apply Advanced.lift (mov_operation_except 128 src)
  exact Advanced.store d hs canon (size := 128) (by unfold UserAccess.Width; decide) _ _ _

omit inst in
theorem select2B (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) :
    (Select_Legacy_1_Opcode_2B c true sse sse2 b = .ok 1 ∧ b.extractLsb' 6 2 ≠ 3) ∨
    (Select_Legacy_1_Opcode_2B c true sse sse2 b = .ok 2 ∧ b.extractLsb' 6 2 ≠ 3) ∨
    Select_Legacy_1_Opcode_2B c true sse sse2 b = .ok (-1) ∨
    Select_Legacy_1_Opcode_2B c true sse sse2 b = .ok (-2) ∨
    Select_Legacy_1_Opcode_2B c true sse sse2 b = .ok 0 := by
  by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
    cases sse <;> cases sse2 <;>
    simp [Select_Legacy_1_Opcode_2B,x86_runtime,pure,Except.pure,md,osz,HAnd.hAnd,AndOp.and,strictAnd]

theorem move2B (op : Opcode i s true c ip 0x2b n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (read : Fx.ModByte i s ip j k b) :
    PathReplay i s := by
  obtain ⟨a,t,_,cp⟩ := features d k
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode2B _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_2B
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.step a (fun z v => (cp z v).1)
  apply Selected.step t (fun z v => (cp z v).2.1)
  rcases select2B c b a t with ⟨sel,md⟩|⟨sel,md⟩|sel|sel|sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (storeNTpd op d extra _ _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (storeNTps op d extra _ _ _ md)
  · apply Selected.lift sel
    exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE2" (by decide +kernel))
  · apply Selected.lift sel
    exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE" (by decide +kernel))
  · apply Selected.lift sel
    apply Selected.mode d
    apply Selected.branch d
    apply Selected.mode d
    apply Selected.branch d
    apply Selected.mode d
    apply Selected.branch d
    exact gap op "unselected instruction form" (by decide +kernel)

end FxMove
end Kernel.Proofs.Direct.UserInstr
