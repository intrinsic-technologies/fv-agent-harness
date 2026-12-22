import Kernel.Proofs.UserAccessMoves
import Kernel.Proofs.UserInstrOperandState
import Kernel.Proofs.UserInstrPackedShiftForms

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

theorem psDecode71 (op : Opcode i s true c ip 0x71 n j keep) (d : DecoderState inst i s)
    (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  obtain ⟨_,sse2,mmx,cp⟩ := features d k
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode71 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_71
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.step mmx (fun z v => (cp z v).2.2)
  apply Selected.step sse2 (fun z v => (cp z v).2.1)
  rcases psSelect71 c b mmx sse2 with sel | ⟨sel,md⟩ | sel | ⟨sel,md⟩ | sel | ⟨sel,md⟩ | sel | sel | sel | sel | sel | sel | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (ps_PSLLW_MMXq_IMMb op d _)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (ps_PSLLW_XMMdq_IMMb op d _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (ps_PSRLW_MMXq_IMMb op d _)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (ps_PSRLW_XMMdq_IMMb op d _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (ps_PSRAW_MMXq_IMMb op d _)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (ps_PSRAW_XMMdq_IMMb op d _ _ md)
  · apply Selected.lift sel
    exact Selected.unit (gap op "disabled decoder capability: CPUID_MMX" (by decide +kernel))
  · apply Selected.lift sel
    exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE2" (by decide +kernel))
  · apply Selected.lift sel
    exact Selected.unit (gap op "disabled decoder capability: CPUID_MMX" (by decide +kernel))
  · apply Selected.lift sel
    exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE2" (by decide +kernel))
  · apply Selected.lift sel
    exact Selected.unit (gap op "disabled decoder capability: CPUID_MMX" (by decide +kernel))
  · apply Selected.lift sel
    exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE2" (by decide +kernel))
  · apply Selected.lift sel
    repeat (first | apply Selected.mode d | apply Selected.branch d)
    exact gap op "unselected instruction form" (by decide +kernel)

theorem psDecode72 (op : Opcode i s true c ip 0x72 n j keep) (d : DecoderState inst i s)
    (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  obtain ⟨_,sse2,mmx,cp⟩ := features d k
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode72 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_72
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.step mmx (fun z v => (cp z v).2.2)
  apply Selected.step sse2 (fun z v => (cp z v).2.1)
  rcases psSelect72 c b mmx sse2 with sel | ⟨sel,md⟩ | sel | ⟨sel,md⟩ | sel | ⟨sel,md⟩ | sel | sel | sel | sel | sel | sel | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (ps_PSLLD_MMXq_IMMb op d _)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (ps_PSLLD_XMMdq_IMMb op d _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (ps_PSRLD_MMXq_IMMb op d _)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (ps_PSRLD_XMMdq_IMMb op d _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (ps_PSRAD_MMXq_IMMb op d _)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (ps_PSRAD_XMMdq_IMMb op d _ _ md)
  · apply Selected.lift sel
    exact Selected.unit (gap op "disabled decoder capability: CPUID_MMX" (by decide +kernel))
  · apply Selected.lift sel
    exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE2" (by decide +kernel))
  · apply Selected.lift sel
    exact Selected.unit (gap op "disabled decoder capability: CPUID_MMX" (by decide +kernel))
  · apply Selected.lift sel
    exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE2" (by decide +kernel))
  · apply Selected.lift sel
    exact Selected.unit (gap op "disabled decoder capability: CPUID_MMX" (by decide +kernel))
  · apply Selected.lift sel
    exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE2" (by decide +kernel))
  · apply Selected.lift sel
    repeat (first | apply Selected.mode d | apply Selected.branch d)
    exact gap op "unselected instruction form" (by decide +kernel)

theorem psDecode73 (op : Opcode i s true c ip 0x73 n j keep) (d : DecoderState inst i s)
    (read : Fx.ModByte i s ip j k b) : PathReplay i s := by
  obtain ⟨_,sse2,mmx,cp⟩ := features d k
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode73 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_73
  apply Selected.add 1
  apply Selected.modRM read
  apply Selected.mode d
  apply Selected.step mmx (fun z v => (cp z v).2.2)
  apply Selected.step sse2 (fun z v => (cp z v).2.1)
  rcases psSelect73 c b mmx sse2 with sel | ⟨sel,md⟩ | sel | ⟨sel,md⟩ | ⟨sel,md⟩ | ⟨sel,md⟩ | sel | sel | sel | sel | sel | sel | sel
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (ps_PSLLQ_MMXq_IMMb op d _)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (ps_PSLLQ_XMMdq_IMMb op d _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (ps_PSRLQ_MMXq_IMMb op d _)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (ps_PSRLQ_XMMdq_IMMb op d _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (ps_PSLLDQ_XMMdq_IMMb op d _ _ md)
  · apply Selected.lift sel
    apply Selected.add 2
    exact Selected.unit (ps_PSRLDQ_XMMdq_IMMb op d _ _ md)
  · apply Selected.lift sel
    exact Selected.unit (gap op "disabled decoder capability: CPUID_MMX" (by decide +kernel))
  · apply Selected.lift sel
    exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE2" (by decide +kernel))
  · apply Selected.lift sel
    exact Selected.unit (gap op "disabled decoder capability: CPUID_MMX" (by decide +kernel))
  · apply Selected.lift sel
    exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE2" (by decide +kernel))
  · apply Selected.lift sel
    exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE2" (by decide +kernel))
  · apply Selected.lift sel
    exact Selected.unit (gap op "disabled decoder capability: CPUID_SSE2" (by decide +kernel))
  · apply Selected.lift sel
    repeat (first | apply Selected.mode d | apply Selected.branch d)
    exact gap op "unselected instruction form" (by decide +kernel)

end Kernel.Proofs.Direct.UserInstr.FxMove

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false

theorem Opcode.packedShift [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (hit : x ∈ [0x71,0x72,0x73]) :
    PathReplay i s := by
  have _ := extra
  rcases op.packedMod d hit with done | ⟨_,_,read⟩
  · exact done
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl
  · exact FxMove.psDecode71 op d read
  · exact FxMove.psDecode72 op d read
  · exact FxMove.psDecode73 op d read

end Kernel.Proofs.Direct.UserInstr
