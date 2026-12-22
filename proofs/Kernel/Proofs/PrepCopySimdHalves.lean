import Kernel.Proofs.PrepCopySimdDecode
import Kernel.Proofs.PrepCopySimdMemory
import X86Proofs.Instructions.Movlps.Operation
import X86Proofs.Instructions.Movhps.Operation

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

omit inst in
theorem selectHalf (c : Instruction_Context) (b : BitVec 8) (sse sse2 : Bool) :
    (Select_Legacy_1_Opcode_13 c true sse sse2 b = .ok 1 ∧ b.extractLsb' 6 2 ≠ 3) ∨
    (Select_Legacy_1_Opcode_13 c true sse sse2 b = .ok 2 ∧ b.extractLsb' 6 2 ≠ 3) ∨
    Select_Legacy_1_Opcode_13 c true sse sse2 b = .ok (-1) ∨
    Select_Legacy_1_Opcode_13 c true sse sse2 b = .ok (-2) ∨
    Select_Legacy_1_Opcode_13 c true sse sse2 b = .ok 0 := by
  by_cases md : b.extractLsb' 6 2 = 3#2 <;> cases osz : c.osz_prefix_present <;>
    cases sse <;> cases sse2 <;>
    simp [Select_Legacy_1_Opcode_13,x86_runtime,pure,Except.pure,md,osz,HAnd.hAnd,AndOp.and,strictAnd]

set_option hygiene false in
local macro "store_half" form:ident operation:ident size:num : tactic => `(tactic| (
  apply Selected.add 2
  apply Selected.unit
  unfold $form
  refine Selected.address d md (fun _ _ _ _ _ _ canon which => ?_)
  refine Selected.xmm d _ 128 (by decide) (by decide) (fun src => ?_)
  refine Selected.relative d extra which (fun _ _ hs => ?_)
  apply Selected.branch d
  apply Selected.branch d
  apply Selected.branch d
  try apply Selected.branch d
  apply Selected.cr4 d
  apply Selected.cr0 d
  apply Selected.next
  apply Advanced.lift ($operation $size src)
  exact Advanced.store d hs canon (size := 64) (by unfold UserAccess.Width; decide) _ _ _))

set_option hygiene false in
local macro "half_decoder" dispatch:ident dec:ident single:ident double:ident
    operation:ident : tactic => `(tactic| (
  obtain ⟨a,t,_,cp⟩ := features d k
  refine Selected.dispatch (op := op) (fun z v =>
    $dispatch _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold $dec
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.step a (fun z v => (cp z v).1)
  apply Selected.step t (fun z v => (cp z v).2.1)
  rcases selectHalf c b a t with ⟨sel,md⟩|⟨sel,md⟩|sel|sel|sel
  · apply Selected.lift sel
    store_half $single $operation 32
  · apply Selected.lift sel
    store_half $double $operation 64
  · apply Selected.lift sel
    exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE" (by decide +kernel))
  · apply Selected.lift sel
    exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE2" (by decide +kernel))
  · apply Selected.lift sel
    apply Selected.mode d
    apply Selected.branch d
    apply Selected.mode d
    apply Selected.branch d
    apply Selected.mode d
    apply Selected.branch d
    exact gap op "unselected instruction form" (by decide +kernel)))

theorem move13 (op : Opcode i s true c ip 0x13 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (read : Fx.ModByte i s ip j k b) :
    PathReplay i s := by
  half_decoder decodeLegacy1_run_of_opcode13 Decode_Legacy_1_Opcode_13
    Instructions.MOVLPS_MEMq_XMMq Instructions.MOVLPD_MEMq_XMMsd movlp_store_operation

theorem move17 (op : Opcode i s true c ip 0x17 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (read : Fx.ModByte i s ip j k b) :
    PathReplay i s := by
  half_decoder decodeLegacy1_run_of_opcode17 Decode_Legacy_1_Opcode_17
    Instructions.MOVHPS_MEMq_XMMps Instructions.MOVHPD_MEMq_XMMsd movhp_store_operation

end FxMove
end Kernel.Proofs.Direct.UserInstr
