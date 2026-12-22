import Kernel.Proofs.UserInstrSegmentFormsBase

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable UserAccess
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

namespace SegmentForms

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context}

private def pushFsBody (ip : Addr) (c : Instruction_Context) (width : Int) : Prefix.SM Unit := do
  let src : Segment_Selector := (← get).FS.selector
  if c.lock_prefix_present then
    liftM Report_Invalid_Opcode
  modify ({ · with Next_IP := ip })
  Instructions.Operations.PUSH_SEG width src

private def pushGsBody (ip : Addr) (c : Instruction_Context) (width : Int) : Prefix.SM Unit := do
  let src : Segment_Selector := (← get).GS.selector
  if c.lock_prefix_present then
    liftM Report_Invalid_Opcode
  modify ({ · with Next_IP := ip })
  Instructions.Operations.PUSH_SEG width src

theorem pushFsForm (h : StackReady inst i s) (mode : c.is_mode64 = true) (ip : Addr) :
    StackForm i s ip (Instructions.PUSH_FS ip c) := by
  rcases stackWidth_cases mode with eq|eq
  · refine StackForm.ofRun c.lock_prefix_present ?_ (pushRun16 (h.next ip) s.FS.selector)
    intro z hz
    change (pushFsBody ip c (stackWidth c)).run z = _
    rw [eq]
    unfold pushFsBody
    obtain ⟨_,_,_,_,rfl⟩ := hz
    cases c.lock_prefix_present <;> rfl
  · refine StackForm.ofRun c.lock_prefix_present ?_ (pushRun64 (h.next ip) s.FS.selector)
    intro z hz
    change (pushFsBody ip c (stackWidth c)).run z = _
    rw [eq]
    unfold pushFsBody
    obtain ⟨_,_,_,_,rfl⟩ := hz
    cases c.lock_prefix_present <;> rfl

theorem pushGsForm (h : StackReady inst i s) (mode : c.is_mode64 = true) (ip : Addr) :
    StackForm i s ip (Instructions.PUSH_GS ip c) := by
  rcases stackWidth_cases mode with eq|eq
  · refine StackForm.ofRun c.lock_prefix_present ?_ (pushRun16 (h.next ip) s.GS.selector)
    intro z hz
    change (pushGsBody ip c (stackWidth c)).run z = _
    rw [eq]
    unfold pushGsBody
    obtain ⟨_,_,_,_,rfl⟩ := hz
    cases c.lock_prefix_present <;> rfl
  · refine StackForm.ofRun c.lock_prefix_present ?_ (pushRun64 (h.next ip) s.GS.selector)
    intro z hz
    change (pushGsBody ip c (stackWidth c)).run z = _
    rw [eq]
    unfold pushGsBody
    obtain ⟨_,_,_,_,rfl⟩ := hz
    cases c.lock_prefix_present <;> rfl

end SegmentForms

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context}
    {ip : Addr} {n j : Nat} {keep : Bool}

theorem Opcode.pushFs (op : Opcode i s true c ip 0xa0 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : FullReplay i s := by
  have h := (d.stackReady extra).after j
  have can : Canonical (BitVec.add ip 1#64) := Canonical.next (op.low d) (k := 1) (by decide)
  refine op.stackStepEscape d (.form can (SegmentForms.pushFsForm h op.legacy.1.1.1 _)) ?_
  intro z v
  have mode := d.mode.after v j
  rw [decodeLegacy1_run_of_opcodeA0 _ _ _ _ op.legacy.1.1.2.1 mode (op.read z v)]
  apply congrArg some
  unfold Decode_Legacy_1_Opcode_A0
  decoder_select (afterFetches z j) mode (features d.hardware.machine.env (afterFetches z j)) [] rfl
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
    (s := afterFetches z j) rfl).trans ?_
  exact specM_bind_pure_unit_run _ _

theorem Opcode.pushGs (op : Opcode i s true c ip 0xa8 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : FullReplay i s := by
  have h := (d.stackReady extra).after j
  have can : Canonical (BitVec.add ip 1#64) := Canonical.next (op.low d) (k := 1) (by decide)
  refine op.stackStepEscape d (.form can (SegmentForms.pushGsForm h op.legacy.1.1.1 _)) ?_
  intro z v
  have mode := d.mode.after v j
  rw [decodeLegacy1_run_of_opcodeA8 _ _ _ _ op.legacy.1.1.2.1 mode (op.read z v)]
  apply congrArg some
  unfold Decode_Legacy_1_Opcode_A8
  decoder_select (afterFetches z j) mode (features d.hardware.machine.env (afterFetches z j)) [] rfl
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
    (s := afterFetches z j) rfl).trans ?_
  exact specM_bind_pure_unit_run _ _

end Kernel.Proofs.Direct.UserInstr
