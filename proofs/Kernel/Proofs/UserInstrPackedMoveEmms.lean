import Kernel.Proofs.UserInstrPackedMoveBase

namespace Kernel.Proofs.Direct.UserInstr.FxMove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {x b : BitVec 8} {keep : Bool}

omit inst in
theorem emptied : Fx.Uniform Instructions.Operations.EMMS := by
  unfold Instructions.Operations.EMMS
  exact Fx.Uniform.bind (Fx.Uniform.value (v := (0xFFFF : BitVec 16)) (fun _ => rfl))
    (fun v => Fx.Uniform.bind (Fx.Uniform.tag v) (fun _ => Fx.Uniform.setTOP 0))

theorem formEmms (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s) :
    Selected op k (Instructions.EMMS (BitVec.add ip 1#64) c) := by
  unfold Instructions.EMMS
  repeat apply Selected.branch d
  apply Selected.em d
  apply Selected.em d
  apply Selected.ts d
  apply Selected.ts d
  apply Selected.checkPending d
  refine regAt op d (canon1 op d) ?_
  refine (Fx.Sets.next _).thenUniform (fun _ => ?_)
  exact emptied

private def Forms77 (sel : Except (Runtime.Error Empty) Int) : Prop :=
  sel = .ok 1 ∨ sel = .ok (-1) ∨ sel = .ok 0

omit inst in
private theorem select77 (c : Instruction_Context) (mm : Bool) (b : BitVec 8) :
    Forms77 (Select_Legacy_1_Opcode_77 c true mm b) := by
  simp [Select_Legacy_1_Opcode_77,x86_runtime,pure,Except.pure,HAnd.hAnd,AndOp.and,strictAnd,
    HOr.hOr,OrOp.or,strictOr]
  all_goals repeat' split
  all_goals simp [Forms77]

theorem move77 (op : Opcode i s true c ip 0x77 n j keep) (d : DecoderState inst i s) :
    PathReplay i s := by
  refine Selected.dispatch (op := op) (fun z v =>
    decodeLegacy1_run_of_opcode77 _ _ _ _ op.legacy.1.1.2.1 (d.mode.after v j) (op.read z v)) ?_
  unfold Decode_Legacy_1_Opcode_77
  apply Selected.mode d
  obtain ⟨mm,hmm⟩ := Fx.mmx d j
  apply Selected.step mm (fun z v => readCPUIDFeature_run (hmm z v))
  refine Selected.step (0 : BitVec 8) (fun _ _ => rfl) ?_
  have choice := select77 c mm 0
  unfold Forms77 at choice
  rcases choice with sel|sel|sel
  · apply Selected.lift sel
    apply Selected.add 1
    exact Selected.unit (formEmms op d)
  · apply Selected.lift sel
    exact Selected.unit (gap op "disabled decoder capability: CPUID_MMX" (by decide +kernel))
  · apply Selected.lift sel
    apply Selected.mode d
    apply Selected.branch d
    exact gap op "unselected instruction form" (by decide +kernel)

end Kernel.Proofs.Direct.UserInstr.FxMove
