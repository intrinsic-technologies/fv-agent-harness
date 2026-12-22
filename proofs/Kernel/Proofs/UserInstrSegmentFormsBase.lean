import Kernel.Proofs.UserInstrFamilies
import Kernel.Proofs.UserAccessStackDecode
import Kernel.Proofs.PrepTablesUserInstrAssign
import Kernel.Proofs.FxStateUserInstrOut
import X86Proofs.Step.Escape

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

namespace SegmentForms

variable [inst : Bindings] {u t : BusCpu} {ip : Addr} {c : Instruction_Context}

set_option hygiene false in
local macro "legacy1_dispatch" : tactic => `(tactic| (
  unfold Decode_Legacy_1
  rw [ite_eq_right (fun h => Bool.false_ne_true (hrex2.symm.trans h))]
  rw [partialSpecM_liftTotal_bind_run _ _ hfetch]
  rw [partialSpecM_liftTotal_bind_run _ _ hmode]
  rfl))

theorem dispatchA1 (hrex2 : c.rex2_prefix_present = false) (hmode : In64BitMode u)
    (hfetch : (Mem_Fetch ip 8).run t = (.ok 0xA1,u)) :
    (Decode_Legacy_1 ip c).run t = some ((Decode_Legacy_1_Opcode_A1 ip c).run u) := by
  legacy1_dispatch

theorem dispatchA9 (hrex2 : c.rex2_prefix_present = false) (hmode : In64BitMode u)
    (hfetch : (Mem_Fetch ip 8).run t = (.ok 0xA9,u)) :
    (Decode_Legacy_1 ip c).run t = some ((Decode_Legacy_1_Opcode_A9 ip c).run u) := by
  legacy1_dispatch

theorem dispatchB2 (hrex2 : c.rex2_prefix_present = false) (hmode : In64BitMode u)
    (hfetch : (Mem_Fetch ip 8).run t = (.ok 0xB2,u)) :
    (Decode_Legacy_1 ip c).run t = some ((Decode_Legacy_1_Opcode_B2 ip c).run u) := by
  legacy1_dispatch

theorem dispatchB4 (hrex2 : c.rex2_prefix_present = false) (hmode : In64BitMode u)
    (hfetch : (Mem_Fetch ip 8).run t = (.ok 0xB4,u)) :
    (Decode_Legacy_1 ip c).run t = some ((Decode_Legacy_1_Opcode_B4 ip c).run u) := by
  legacy1_dispatch

theorem dispatchB5 (hrex2 : c.rex2_prefix_present = false) (hmode : In64BitMode u)
    (hfetch : (Mem_Fetch ip 8).run t = (.ok 0xB5,u)) :
    (Decode_Legacy_1 ip c).run t = some ((Decode_Legacy_1_Opcode_B5 ip c).run u) := by
  legacy1_dispatch

omit inst in
theorem updateStack (t : BusCpu) (stack : t.SS.is_stack = some true) (mode : In64BitMode t)
    (r : Addr) :
    (Update_Stack_Pointer t.SS r).run t = (.ok (),(Operand.reg 4 : Operand 64).write t r) := by
  unfold Update_Stack_Pointer
  rw [stack]
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (stackAddressSize_run_of_stack _ _ stack mode)
  exact rspWrite_run _ _

end SegmentForms

open UserAccess

section stack
variable [inst : Bindings] {s : BusCpu} {i : Fin 16}

theorem SegmentForms.popSegOp (a : AccessState inst i s) (stack : s.SS.is_stack = some true)
    (code : s.SS.is_code.isSome) (data : s.SS.is_64bit_mode_data_segment.isSome)
    {w : Nat} (size : StackSize w) :
    (∃ e, DataFault e ∧ ∀ z, Prefix.Variant i s z →
      (Instructions.Operations.POP_SEG w).run z = (.error e,afterFetches z 1)) ∨
    (∃ v : BitVec 16, ∀ z, Prefix.Variant i s z →
      (Instructions.Operations.POP_SEG w).run z =
        (.ok (v,stackPtr s + BitVec.ofNat 64 (w/8)),dataAccess z "load")) := by
  rcases UserAccess.pop a.hardware a.holes a.backed stack code data (stackPtr s) (n := 16) (stride := w)
      (.inl rfl) size with ⟨e,err,fail⟩ | ⟨v,run⟩
  · refine .inl ⟨e,err,?_⟩
    intro z hz
    have bad := fail z hz
    obtain ⟨_,_,_,_,rfl⟩ := hz
    unfold Instructions.Operations.POP_SEG
    simp only [size.valid,assert_of_true,pure_bind]
    spec_run_until [MonadState.get => get_run _,RSP => rsp_run _]
    exact specM_bind_run_error _ _ bad
  · refine .inr ⟨v,?_⟩
    intro z hz
    have ok := run z hz
    obtain ⟨_,_,_,_,rfl⟩ := hz
    unfold Instructions.Operations.POP_SEG
    simp only [size.valid,assert_of_true,pure_bind]
    spec_run [MonadState.get => get_run _,RSP => rsp_run _,Pop_Stack => ok]

theorem SegmentForms.pushSeg64 (a : AccessState inst i s) (stack : s.SS.is_stack = some true)
    (cs : s.CS.selector = 0x2b) (sel : BitVec 16) :
    (∃ e bits, DataFault e ∧ ∀ z, Prefix.Variant i s z →
      (Instructions.Operations.PUSH_SEG 64 sel).run z = (.error e,skipBits z bits)) ∨
    (∃ ops, Confined i ops ∧ ∀ z, Prefix.Variant i s z →
      (Instructions.Operations.PUSH_SEG 64 sel).run z =
        (.ok (),{afterPush z ops with GPR := pushRegs s 64})) := by
  rcases UserAccess.push a.hardware a.holes a.backed stack cs (stackPtr s)
      (BitVec.ofNat (Int.toNat 64) sel.toNat : BitVec 64) (n := 64) (stride := 64)
      (.inr (.inr rfl)) (.inr (.inr rfl)) true with ⟨e,bits,err,fail⟩ | ⟨ops,hc,run⟩
  · refine .inl ⟨e,bits,err,?_⟩
    intro z hz
    have bad := fail z hz
    have mode : In64BitMode z := by
      obtain ⟨_,_,_,_,rfl⟩ := hz
      exact in64BitMode_of_flatCode64 a.hardware.flat a.hardware.machine.lma
    obtain ⟨_,_,_,_,rfl⟩ := hz
    unfold Instructions.Operations.PUSH_SEG
    spec_bind_rfl
    spec_run_until [In_64Bit_Mode => mode,MonadState.get => get_run _,RSP => rsp_run _]
    exact specM_bind_run_error _ _ bad
  · refine .inr ⟨ops,hc,?_⟩
    intro z hz
    have ok := run z hz
    have mode : In64BitMode z := by
      obtain ⟨_,_,_,_,rfl⟩ := hz
      exact in64BitMode_of_flatCode64 a.hardware.flat a.hardware.machine.lma
    obtain ⟨_,_,_,_,rfl⟩ := hz
    unfold Instructions.Operations.PUSH_SEG
    spec_bind_rfl
    spec_run [In_64Bit_Mode => mode,MonadState.get => get_run _,RSP => rsp_run _,
      Push_Stack => ok,RSP_write => rspWrite_run _ _]

theorem SegmentForms.pushSeg16 (a : AccessState inst i s) (stack : s.SS.is_stack = some true)
    (cs : s.CS.selector = 0x2b) (sel : BitVec 16) :
    (∃ e bits, DataFault e ∧ ∀ z, Prefix.Variant i s z →
      (Instructions.Operations.PUSH_SEG 16 sel).run z = (.error e,skipBits z bits)) ∨
    (∃ ops, Confined i ops ∧ ∀ z, Prefix.Variant i s z →
      (Instructions.Operations.PUSH_SEG 16 sel).run z =
        (.ok (),{afterPush z ops with GPR := pushRegs s 16})) := by
  rcases UserAccess.push a.hardware a.holes a.backed stack cs (stackPtr s) sel (n := 16) (stride := 16)
      (.inl rfl) (.inl rfl) false with ⟨e,bits,err,fail⟩ | ⟨ops,hc,run⟩
  · refine .inl ⟨e,bits,err,?_⟩
    intro z hz
    have bad := fail z hz
    have mode : In64BitMode z := by
      obtain ⟨_,_,_,_,rfl⟩ := hz
      exact in64BitMode_of_flatCode64 a.hardware.flat a.hardware.machine.lma
    obtain ⟨_,_,_,_,rfl⟩ := hz
    unfold Instructions.Operations.PUSH_SEG
    spec_bind_rfl
    spec_run_until [In_64Bit_Mode => mode,MonadState.get => get_run _,RSP => rsp_run _]
    exact specM_bind_run_error _ _ bad
  · refine .inr ⟨ops,hc,?_⟩
    intro z hz
    have ok := run z hz
    have mode : In64BitMode z := by
      obtain ⟨_,_,_,_,rfl⟩ := hz
      exact in64BitMode_of_flatCode64 a.hardware.flat a.hardware.machine.lma
    obtain ⟨_,_,_,_,rfl⟩ := hz
    unfold Instructions.Operations.PUSH_SEG
    spec_bind_rfl
    spec_run [In_64Bit_Mode => mode,MonadState.get => get_run _,RSP => rsp_run _,
      Push_Stack => ok,RSP_write => rspWrite_run _ _]

theorem SegmentForms.pushRun64 (h : StackReady inst i s) (sel : BitVec 16) :
    StackRun i s (Instructions.Operations.PUSH_SEG 64 sel) := by
  rcases SegmentForms.pushSeg64 h.toAccessState h.stack h.cs sel with
      ⟨e,b,err,fail⟩ | ⟨ops,hc,run⟩
  · exact .failure e b err fail
  · refine ⟨.ok (),pushRegs s 64,oracleSkip s.oracle 336,["store"],ops,hc,
      fun _ eq => by contradiction,?_⟩
    intro z hz
    rw [run z hz]
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl

theorem SegmentForms.pushRun16 (h : StackReady inst i s) (sel : BitVec 16) :
    StackRun i s (Instructions.Operations.PUSH_SEG 16 sel) := by
  rcases SegmentForms.pushSeg16 h.toAccessState h.stack h.cs sel with
      ⟨e,b,err,fail⟩ | ⟨ops,hc,run⟩
  · exact .failure e b err fail
  · refine ⟨.ok (),pushRegs s 16,oracleSkip s.oracle 336,["store"],ops,hc,
      fun _ eq => by contradiction,?_⟩
    intro z hz
    rw [run z hz]
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl

end stack

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context}
    {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}

theorem Opcode.stackStepEscape (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) {act : Prefix.SM Unit} (step : StackStep i s j act)
    (decode : ∀ z, Prefix.Variant i s z → (Decode_Legacy_1 ip c).run (afterFetches z n) =
      some (act.run (afterFetches z j))) : FullReplay i s := by
  rcases step with ⟨e,k,bad,fail⟩ | ⟨r,next,regs,o,ev,ops,can,hc,f,run⟩
  · have fault : ∃ info : Exception_Info, e = .raised (.Exception_Info info) ∧
        (info.vector = GP_Exception ∨ info.vector = PF_Exception ∨ info.vector = UD_Exception) := by
      rcases bad with ⟨info,rfl,vec⟩|rfl
      · exact ⟨info,rfl,vec.imp_right Or.inl⟩
      · exact ⟨⟨UD_Exception,0,0⟩,rfl,.inr (.inr rfl)⟩
    obtain ⟨info,rfl,vec⟩ := fault
    exact .fault d.ready k info vec fun z v =>
      op.error v ((decode z v).trans (congrArg some (fail z v)))
  · let u : Regs := {Regs.linear s next s.RFLAGS with regs := regs}
    let eff : MemEffect := ⟨o,ev,ops⟩
    have replay (z : BusCpu) (v : Prefix.Variant i s z) :
        (decoder true ip c).run (afterFetches z n) = some (r,u.apply (eff.apply z)) := by
      refine (decode z v).trans (congrArg some ((run z v).trans ?_))
      obtain ⟨_,_,_,_,rfl⟩ := v
      rfl
    cases r with
    | error e => exact op.memoryFault d u (.refl _) eff hc (f e rfl) replay
    | ok y =>
      cases y
      exact op.memory d u (.refl _) eff hc (.straight rfl can) replay

end Kernel.Proofs.Direct.UserInstr
