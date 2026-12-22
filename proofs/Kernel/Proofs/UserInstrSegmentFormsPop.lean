import Kernel.Proofs.UserInstrSegmentFormsBase

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable UserAccess
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

namespace SegmentForms

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context}

def popFsTail (width : Int) : Prefix.SM Unit := do
  let (result, new_rsp) ← Instructions.Operations.POP_SEG width
  FS.assign (← Load_Data_Segment result[0 +: 16] (← get).FS (← get).RFLAGS false)
  Update_Stack_Pointer (← get).SS new_rsp

private def popFsBody (ip : Addr) (c : Instruction_Context) (width : Int) : Prefix.SM Unit := do
  if c.lock_prefix_present then
    liftM Report_Invalid_Opcode
  modify ({ · with Next_IP := ip })
  popFsTail width

theorem popFsForm (ip : Addr) {w : Nat} (eq : stackWidth c = w) (z : BusCpu) :
    (Instructions.POP_FS ip c).run z =
      if c.lock_prefix_present then (.error Prefix.ud,z)
      else (popFsTail w).run {z with Next_IP := ip} := by
  change (popFsBody ip c (stackWidth c)).run z = _
  rw [eq]
  unfold popFsBody
  cases c.lock_prefix_present <;> rfl

def popGsTail (width : Int) : Prefix.SM Unit := do
  let (result, new_rsp) ← Instructions.Operations.POP_SEG width
  GS.assign (← Load_Data_Segment result[0 +: 16] (← get).GS (← get).RFLAGS false)
  Update_Stack_Pointer (← get).SS new_rsp

private def popGsBody (ip : Addr) (c : Instruction_Context) (width : Int) : Prefix.SM Unit := do
  if c.lock_prefix_present then
    liftM Report_Invalid_Opcode
  modify ({ · with Next_IP := ip })
  popGsTail width

theorem popGsForm (ip : Addr) {w : Nat} (eq : stackWidth c = w) (z : BusCpu) :
    (Instructions.POP_GS ip c).run z =
      if c.lock_prefix_present then (.error Prefix.ud,z)
      else (popGsTail w).run {z with Next_IP := ip} := by
  change (popGsBody ip c (stackWidth c)).run z = _
  rw [eq]
  unfold popGsBody
  cases c.lock_prefix_present <;> rfl

end SegmentForms

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context}
    {ip : Addr} {n j : Nat} {keep : Bool}

theorem Opcode.popFs (op : Opcode i s true c ip 0xa1 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) : FullReplay i s := by
  let ip' := BitVec.add ip 1#64
  have can : Canonical ip' := Canonical.next (op.low d) (k := 1) (by decide)
  have h := ((d.stackReady extra).after j).next ip'
  obtain ⟨w,size,eq⟩ := stackSize op.legacy.1.1.1
  have decode : ∀ z, Prefix.Variant i s z → (decoder true ip c).run (afterFetches z n) =
      some ((Instructions.POP_FS ip' c).run (afterFetches z j)) := by
    intro z v
    have mode := d.mode.after v j
    refine (SegmentForms.dispatchA1 op.legacy.1.1.2.1 mode (op.read z v)).trans ?_
    apply congrArg some
    unfold Decode_Legacy_1_Opcode_A1
    decoder_select (afterFetches z j) mode (features d.hardware.machine.env (afterFetches z j)) [] rfl
    refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
      (s := afterFetches z j) rfl).trans ?_
    exact specM_bind_pure_unit_run _ _
  cases lock : c.lock_prefix_present
  case true =>
    refine .fault d.ready j ⟨UD_Exception,0,0⟩ (.inr (.inr rfl)) fun z v =>
      op.error v ((decode z v).trans (congrArg some ?_))
    exact (SegmentForms.popFsForm ip' eq _).trans (ite_eq_left_of_eq_true _ _ (eq_true lock))
  have tail : ∀ z, Prefix.Variant i s z → (decoder true ip c).run (afterFetches z n) =
      some ((SegmentForms.popFsTail w).run {afterFetches z j with Next_IP := ip'}) := by
    intro z v
    refine (decode z v).trans (congrArg some ?_)
    exact (SegmentForms.popFsForm ip' eq _).trans
      (ite_eq_right_of_eq_false _ _ (eq_false (fun bad => Bool.false_ne_true (lock.symm.trans bad))))
  rcases SegmentForms.popSegOp h.toAccessState h.stack h.code h.data size with
      ⟨e,err,fail⟩ | ⟨v16,popped⟩
  · let T := afterFetches {afterFetches s j with Next_IP := ip'} 1
    refine op.memoryFault d (Regs.linear s ip' s.RFLAGS) (.refl _) (Fx.noData T)
      (Fx.noData_confined i T) err ?_
    intro z v
    rw [tail z v]
    apply congrArg some
    unfold SegmentForms.popFsTail
    refine (specM_bind_run_error _ _ (fail _ (variantNext (variantAfter v j) ip'))).trans ?_
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  have src0 := Selector.before_source d gap j true ip'
  rcases Selector.data_cases (inst := inst) i d.ready.segments.fsRole (v16[0 +: 16]) with
      ⟨b,k,bad⟩|⟨b,out,cache,good⟩
  · refine op.memoryException d (Regs.linear s ip' s.RFLAGS) (.refl _)
      (Selector.effects s j true b) (Selector.confined i _ _ _ _) ⟨GP_Exception,0,k⟩
      (show UserFault.Hardware GP_Exception by unfold UserFault.Hardware; decide)
      (show GP_Exception ≠ 1 by decide) ?_
    intro z v
    have src := src0.variant (Selector.before_variant v j true ip')
    have base := Selector.effects_next v j true b ip'
    have pv := popped _ (variantNext (variantAfter v j) ip')
    rw [tail z v]
    apply congrArg some
    unfold SegmentForms.popFsTail
    rw [specM_bind_run _ _ pv]
    obtain ⟨_,_,_,_,rfl⟩ := v
    dsimp only
    spec_bind_rfl
    spec_bind_rfl
    refine (specM_bind_run_error _ _ (bad _ src _)).trans ?_
    exact congrArg (fun t => (Except.error (Selector.fault k),t)) base.symm
  · let u : Regs := {Regs.linear s ip' s.RFLAGS with
      regs := ((Operand.reg 4 : Operand 64).write s (stackPtr s + BitVec.ofNat 64 (w/8))).GPR}
    refine op.segment d u (.refl _) (Selector.effects s j true b) (Selector.confined i _ _ _ _)
      (.straight rfl can) (.fs out cache) true ?_
    intro z v
    have src := src0.variant (Selector.before_variant v j true ip')
    have pv := popped _ (variantNext (variantAfter v j) ip')
    rw [tail z v]
    apply congrArg some
    unfold SegmentForms.popFsTail
    rw [specM_bind_run _ _ pv]
    obtain ⟨_,_,_,_,rfl⟩ := v
    dsimp only
    spec_bind_rfl
    spec_bind_rfl
    spec_bind_with (good _ src _)
    spec_bind_rfl
    spec_bind_rfl
    cases b
    all_goals
      refine (SegmentForms.updateStack _ ?_ ?_ _).trans ?_
      · exact d.ready.fields.stack
      · exact in64BitMode_of_flatCode64 d.hardware.flat d.hardware.machine.lma
      rfl

theorem Opcode.popGs (op : Opcode i s true c ip 0xa9 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) : FullReplay i s := by
  let ip' := BitVec.add ip 1#64
  have can : Canonical ip' := Canonical.next (op.low d) (k := 1) (by decide)
  have h := ((d.stackReady extra).after j).next ip'
  obtain ⟨w,size,eq⟩ := stackSize op.legacy.1.1.1
  have decode : ∀ z, Prefix.Variant i s z → (decoder true ip c).run (afterFetches z n) =
      some ((Instructions.POP_GS ip' c).run (afterFetches z j)) := by
    intro z v
    have mode := d.mode.after v j
    refine (SegmentForms.dispatchA9 op.legacy.1.1.2.1 mode (op.read z v)).trans ?_
    apply congrArg some
    unfold Decode_Legacy_1_Opcode_A9
    decoder_select (afterFetches z j) mode (features d.hardware.machine.env (afterFetches z j)) [] rfl
    refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
      (s := afterFetches z j) rfl).trans ?_
    exact specM_bind_pure_unit_run _ _
  cases lock : c.lock_prefix_present
  case true =>
    refine .fault d.ready j ⟨UD_Exception,0,0⟩ (.inr (.inr rfl)) fun z v =>
      op.error v ((decode z v).trans (congrArg some ?_))
    exact (SegmentForms.popGsForm ip' eq _).trans (ite_eq_left_of_eq_true _ _ (eq_true lock))
  have tail : ∀ z, Prefix.Variant i s z → (decoder true ip c).run (afterFetches z n) =
      some ((SegmentForms.popGsTail w).run {afterFetches z j with Next_IP := ip'}) := by
    intro z v
    refine (decode z v).trans (congrArg some ?_)
    exact (SegmentForms.popGsForm ip' eq _).trans
      (ite_eq_right_of_eq_false _ _ (eq_false (fun bad => Bool.false_ne_true (lock.symm.trans bad))))
  rcases SegmentForms.popSegOp h.toAccessState h.stack h.code h.data size with
      ⟨e,err,fail⟩ | ⟨v16,popped⟩
  · let T := afterFetches {afterFetches s j with Next_IP := ip'} 1
    refine op.memoryFault d (Regs.linear s ip' s.RFLAGS) (.refl _) (Fx.noData T)
      (Fx.noData_confined i T) err ?_
    intro z v
    rw [tail z v]
    apply congrArg some
    unfold SegmentForms.popGsTail
    refine (specM_bind_run_error _ _ (fail _ (variantNext (variantAfter v j) ip'))).trans ?_
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  have src0 := Selector.before_source d gap j true ip'
  rcases Selector.data_cases (inst := inst) i d.ready.segments.gsRole (v16[0 +: 16]) with
      ⟨b,k,bad⟩|⟨b,out,cache,good⟩
  · refine op.memoryException d (Regs.linear s ip' s.RFLAGS) (.refl _)
      (Selector.effects s j true b) (Selector.confined i _ _ _ _) ⟨GP_Exception,0,k⟩
      (show UserFault.Hardware GP_Exception by unfold UserFault.Hardware; decide)
      (show GP_Exception ≠ 1 by decide) ?_
    intro z v
    have src := src0.variant (Selector.before_variant v j true ip')
    have base := Selector.effects_next v j true b ip'
    have pv := popped _ (variantNext (variantAfter v j) ip')
    rw [tail z v]
    apply congrArg some
    unfold SegmentForms.popGsTail
    rw [specM_bind_run _ _ pv]
    obtain ⟨_,_,_,_,rfl⟩ := v
    dsimp only
    spec_bind_rfl
    spec_bind_rfl
    refine (specM_bind_run_error _ _ (bad _ src _)).trans ?_
    exact congrArg (fun t => (Except.error (Selector.fault k),t)) base.symm
  · let u : Regs := {Regs.linear s ip' s.RFLAGS with
      regs := ((Operand.reg 4 : Operand 64).write s (stackPtr s + BitVec.ofNat 64 (w/8))).GPR}
    refine op.segment d u (.refl _) (Selector.effects s j true b) (Selector.confined i _ _ _ _)
      (.straight rfl can) (.gs out cache) true ?_
    intro z v
    have src := src0.variant (Selector.before_variant v j true ip')
    have pv := popped _ (variantNext (variantAfter v j) ip')
    rw [tail z v]
    apply congrArg some
    unfold SegmentForms.popGsTail
    rw [specM_bind_run _ _ pv]
    obtain ⟨_,_,_,_,rfl⟩ := v
    dsimp only
    spec_bind_rfl
    spec_bind_rfl
    spec_bind_with (good _ src _)
    spec_bind_rfl
    spec_bind_rfl
    cases b
    all_goals
      refine (SegmentForms.updateStack _ ?_ ?_ _).trans ?_
      · exact d.ready.fields.stack
      · exact in64BitMode_of_flatCode64 d.hardware.flat d.hardware.machine.lma
      rfl

end Kernel.Proofs.Direct.UserInstr
