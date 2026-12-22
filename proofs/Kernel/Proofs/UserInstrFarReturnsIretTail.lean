import Kernel.Proofs.UserInstrFarReturnsIretHeader
import Kernel.Proofs.RunNmiIretLoad

namespace Kernel.Proofs.Direct.UserInstr.Iret
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Statement
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

variable {w : Int} {t t1 t2 : BusCpu}
variable [inst : Bindings] {i : Fin 16} {seg : Segment}

theorem targetCheck (cr4 : t.CR4 = 0x620#64) (rip : Addr) :
    (Emulate_Iret_Target_Check RunNmi.ucs rip true).run t =
      if UserAccess.canonical48 rip then (.ok (),t) else (.error (Selector.fault 0),t) := by
  have la : X86.CR4.LA57.run t = (.ok (t.CR4.extractLsb' 12 1),t) := rfl
  rw [cr4] at la
  have pos : Is_Canonical_Wrt_Position rip
      (if (0x620#64 : Addr).extractLsb' 12 1 == 1#1 then 57 else 48) =
        .ok (UserAccess.canonical48 rip) := by
    rw [show ((0x620#64 : Addr).extractLsb' 12 1 == 1#1) = false from rfl]
    exact UserAccess.position rip
  unfold Emulate_Iret_Target_Check
  spec_bind_with la
  spec_bind_with (liftM_run_of_ok pos t)
  cases UserAccess.canonical48 rip <;> rfl

theorem targetGp (cr4 : t.CR4 = 0x620#64) (rip : Addr) :
    GpOrOk t (Emulate_Iret_Target_Check RunNmi.ucs rip true) := by
  have h := targetCheck cr4 rip
  cases c : UserAccess.canonical48 rip
  · simp only [c,Bool.false_eq_true,↓reduceIte] at h
    exact GpOrOk.gp h
  · simp only [c,↓reduceIte] at h
    exact GpOrOk.ok h

theorem targetFault (o : InterruptBuffer.Ordered inst) (hw : UserState.Hardware inst i t)
    (stack : t.SS.is_stack = some true) (a : Addr) (width : w = 16 ∨ w = 32 ∨ w = 64)
    (rip : Addr) (rf : Exception_Info) :
    (Emulate_Stack_Return_Target_Fault .IRET_Stack t.SS a w RunNmi.ucs rip rf).run t =
      (.error (.raised (.Exception_Info rf)),t) := by
  obtain ⟨el,test⟩ := eligible hw stack a width (.inl rfl)
  have m64 : (Is_64Bit_Code_Segment RunNmi.ucs).run t = (.ok true,t) :=
    RunNmi.ucs_mode t hw.machine.lma
  have cond : Test t (do
      if not (← Emulate_Stack_Return_Order_Eligible t.SS a w 2) then pure true
      else pure (not (← Is_64Bit_Code_Segment RunNmi.ucs)) : Walk.Action Bool) := by
    refine test_bind ⟨el,test⟩ (fun b => ?_)
    cases b
    · exact ⟨_,rfl⟩
    · exact ⟨_,(specM_bind_run _ _ m64).trans rfl⟩
  obtain ⟨c,hc⟩ := cond
  obtain ⟨r,run,gp⟩ := targetGp hw.machine.cr4 rip
  unfold Emulate_Stack_Return_Target_Fault
  simp only [sizeOK width,assert_of_true,pure_bind]
  by_cases pf : rf.vector = PF_Exception
  · simp only [pf,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
    spec_bind_with hc
    cases c
    · try simp only [Bool.false_eq_true,↓reduceIte]
      cases r with
      | ok v =>
        refine (specM_bind_run _ _ (specM_tryCatch_run _ _ run)).trans ?_
        rfl
      | error e =>
        obtain ⟨code,rfl⟩ := gp _ rfl
        refine specM_bind_run_error _ _ ((tryCatch_error _ _ run).trans ?_)
        dsimp only
        simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
        spec_bind_with (select_false o _ _ _ rf pf code)
        rfl
    · rfl
  · have ne : (rf.vector != PF_Exception) = true := bne_iff_ne.mpr pf
    simp only [ne,↓reduceIte]
    rfl

theorem tailRead_ok (width : w = 16 ∨ w = 32 ∨ w = 64) {a r1 after : Addr}
    {rsp : Runtime.Bits w} {ss : BitVec 16}
    (p1 : (Pop_Stack seg a w w).run t = (.ok (rsp,r1),t1))
    (p2 : (Pop_Stack seg r1 16 w).run t1 = (.ok (ss,after),t2)) :
    (Emulate_Buffered_Stack_Return_Tail_Read .IRET_Stack w seg a false RunNmi.ucs).run t =
      (.ok (rsp,ss,after),t2) := by
  unfold Emulate_Buffered_Stack_Return_Tail_Read
  simp only [sizeOK width,beq_self_eq_true,assert_of_true,pure_bind,Bool.false_eq_true,
    ↓reduceIte]
  spec_bind_with p1
  spec_bind_with p2
  rfl

theorem tailRead_fail1 (width : w = 16 ∨ w = 32 ∨ w = 64) {a : Addr} {e : Prefix.Error}
    (p1 : (Pop_Stack seg a w w).run t = (.error e,t1)) :
    (Emulate_Buffered_Stack_Return_Tail_Read .IRET_Stack w seg a false RunNmi.ucs).run t =
      (.error e,t1) := by
  unfold Emulate_Buffered_Stack_Return_Tail_Read
  simp only [sizeOK width,beq_self_eq_true,assert_of_true,pure_bind,Bool.false_eq_true,
    ↓reduceIte]
  exact specM_bind_run_error _ _ p1

theorem tailRead_fail2 (width : w = 16 ∨ w = 32 ∨ w = 64) {a r1 : Addr}
    {rsp : Runtime.Bits w} {e : Prefix.Error}
    (p1 : (Pop_Stack seg a w w).run t = (.ok (rsp,r1),t1))
    (p2 : (Pop_Stack seg r1 16 w).run t1 = (.error e,t2)) :
    (Emulate_Buffered_Stack_Return_Tail_Read .IRET_Stack w seg a false RunNmi.ucs).run t =
      (.error e,t2) := by
  unfold Emulate_Buffered_Stack_Return_Tail_Read
  simp only [sizeOK width,beq_self_eq_true,assert_of_true,pure_bind,Bool.false_eq_true,
    ↓reduceIte]
  spec_bind_with p1
  exact specM_bind_run_error _ _ p2

theorem pair_ok (o : InterruptBuffer.Ordered inst) (hw : UserState.Hardware inst i t)
    (stack : t.SS.is_stack = some true) (a : Addr) (width : w = 16 ∨ w = 32 ∨ w = 64)
    (rip : Addr) {v : Runtime.Bits w × BitVec 16 × Addr}
    (h : (Emulate_Buffered_Stack_Return_Tail_Read .IRET_Stack w t.SS a false RunNmi.ucs).run t =
      (.ok v,t2)) :
    (Emulate_Buffered_Stack_Return_Target_Pair .IRET_Stack w t.SS a RunNmi.ucs rip).run t =
      (.ok v,t2) := by
  unfold Emulate_Buffered_Stack_Return_Target_Pair
  simp only [sizeOK width,beq_self_eq_true,assert_of_true,pure_bind]
  spec_bind_with (pair_plan o hw stack a width)
  unfold Emulate_Buffered_Stack_Return_Target_Transfer
  simp only [sizeOK width,beq_self_eq_true,assert_of_true,pure_bind]
  first
    | exact specM_tryCatch_run _ _ h
    | exact (specM_bind_run _ _ (specM_tryCatch_run _ _ h)).trans rfl

theorem pair_error (o : InterruptBuffer.Ordered inst) (hw : UserState.Hardware inst i t)
    (stack : t.SS.is_stack = some true) (h2 : UserState.Hardware inst i t2)
    (stack2 : t2.SS.is_stack = some true) (same : t2.SS = t.SS)
    (a : Addr) (width : w = 16 ∨ w = 32 ∨ w = 64) (rip : Addr) (rf : Exception_Info)
    (h : (Emulate_Buffered_Stack_Return_Tail_Read .IRET_Stack w t.SS a false RunNmi.ucs).run t =
      (.error (.raised (.Exception_Info rf)),t2)) :
    (Emulate_Buffered_Stack_Return_Target_Pair .IRET_Stack w t.SS a RunNmi.ucs rip).run t =
      (.error (.raised (.Exception_Info rf)),t2) := by
  have tf := targetFault o h2 stack2 a width rip rf
  rw [same] at tf
  unfold Emulate_Buffered_Stack_Return_Target_Pair
  simp only [sizeOK width,beq_self_eq_true,assert_of_true,pure_bind]
  spec_bind_with (pair_plan o hw stack a width)
  unfold Emulate_Buffered_Stack_Return_Target_Transfer
  simp only [sizeOK width,beq_self_eq_true,assert_of_true,pure_bind]
  first
    | exact (tryCatch_error _ _ h).trans (specM_bind_run_error _ _ tf)
    | exact specM_bind_run_error _ _ ((tryCatch_error _ _ h).trans (specM_bind_run_error _ _ tf))

end Kernel.Proofs.Direct.UserInstr.Iret
