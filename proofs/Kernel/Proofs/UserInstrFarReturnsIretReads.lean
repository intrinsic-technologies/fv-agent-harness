import Kernel.Proofs.UserInstrFarReturnsIretPlan
import Kernel.Proofs.PrepTablesUserInstrOutcome

namespace Kernel.Proofs.Direct.UserInstr.Iret
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Statement
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

theorem tryCatch_error {exception σ α : Type} (a : X86.Runtime.SpecM exception σ α)
    (handler : X86.Runtime.Error exception → X86.Runtime.SpecM exception σ α)
    {s t : σ} {e : X86.Runtime.Error exception} (h : a.run s = (.error e,t)) :
    (tryCatch a handler).run s = (handler e).run t := by
  simp only [tryCatch,tryCatchThe,MonadExceptOf.tryCatch,ExceptT.tryCatch,
    ExceptT.run,ExceptT.mk,Bind.bind,StateT.bind] at *
  rw [h]

def GpOrOk {α : Type} (t : BusCpu) (m : Walk.Action α) : Prop :=
  ∃ r, m.run t = (r,t) ∧ ∀ e, r = .error e →
    ∃ code, e = .raised (.Exception_Info ⟨GP_Exception,0,code⟩)

variable {t : BusCpu} {sel : Segment_Selector}

theorem GpOrOk.ok {α : Type} {m : Walk.Action α} {v : α} (h : m.run t = (.ok v,t)) :
    GpOrOk t m :=
  ⟨_,h,fun _ eq => by cases eq⟩

theorem GpOrOk.gp {α : Type} {m : Walk.Action α} {code : BitVec 32}
    (h : m.run t = (.error (.raised (.Exception_Info ⟨GP_Exception,0,code⟩)),t)) : GpOrOk t m :=
  ⟨_,h,fun _ eq => by cases eq; exact ⟨_,rfl⟩⟩

theorem GpOrOk.bind {α β : Type} {m : Walk.Action α} {k : α → Walk.Action β}
    (hm : GpOrOk t m) (hk : ∀ x, GpOrOk t (k x)) : GpOrOk t (m >>= k) := by
  obtain ⟨r,run,gp⟩ := hm
  cases r with
  | error e => exact ⟨_,specM_bind_run_error _ _ run,fun e' eq => by cases eq; exact gp e rfl⟩
  | ok x =>
    obtain ⟨r',run',gp'⟩ := hk x
    exact ⟨r',(specM_bind_run _ _ run).trans run',gp'⟩

variable [inst : Bindings] {i : Fin 16}

omit inst in
theorem csCheck (user : t.CPL = 3) (sel : Segment_Selector) :
    GpOrOk t (Emulate_Stack_Return_CS_Check .IRET_Header sel) := by
  have cpl : (get : Walk.Action BusCpu).run t = (.ok t,t) := rfl
  unfold Emulate_Stack_Return_CS_Check
  rcases Selector.null_cases sel with null | nn
  · refine GpOrOk.gp (code := 0) ?_
    spec_bind_rfl
    spec_bind_with (liftM_run_of_ok null t)
    rfl
  · by_cases low : Runtime.Unsigned (Segment_Selector.RPL sel) < 3
    · refine GpOrOk.gp (code := Selector.errorCode sel) ?_
      spec_bind_rfl
      spec_bind_with (liftM_run_of_ok nn t)
      spec_bind_rfl
      spec_bind_with cpl
      rw [user]
      have hd : decide (Runtime.Unsigned (Segment_Selector.RPL sel) < 3) = true :=
        decide_eq_true low
      revert hd
      generalize decide (Runtime.Unsigned (Segment_Selector.RPL sel) < 3) = b
      intro hd
      subst hd
      rfl
    · refine GpOrOk.ok (v := ()) ?_
      spec_bind_rfl
      spec_bind_with (liftM_run_of_ok nn t)
      spec_bind_rfl
      spec_bind_with cpl
      rw [user]
      have hd : decide (Runtime.Unsigned (Segment_Selector.RPL sel) < 3) = false :=
        decide_eq_false low
      revert hd
      generalize decide (Runtime.Unsigned (Segment_Selector.RPL sel) < 3) = b
      intro hd
      subst hd
      rfl

theorem linearCheck (hw : UserState.Hardware inst i t) (ldtr : t.LDTR = mkNullSeg false)
    (sel : Segment_Selector) :
    GpOrOk t (Calculate_And_Check_Descriptor_Linear_Address sel false false) := by
  rcases Selector.local_cases sel with ldt | global
  · exact GpOrOk.gp (Selector.local_address ldtr ldt)
  · by_cases within : DescriptorRead.descriptorOffset sel + 8 ≤ 64
    · exact GpOrOk.ok (hw.gdt_address sel global within)
    · exact GpOrOk.gp (Selector.outside_address hw global within)

theorem select_false (o : InterruptBuffer.Ordered inst) (g : Buffered_Stack_Return_Group)
    (reason : Stack_Return_Validation_Reason) (known : Addr) (rf : Exception_Info)
    (hr : rf.vector = PF_Exception) (code : BitVec 32) :
    (Select_Stack_Return_Validation_Fault g reason known rf ⟨GP_Exception,0,code⟩).run t =
      (.ok false,t) := by
  unfold InterruptBuffer.Ordered at o
  unfold Select_Stack_Return_Validation_Fault
  rw [o,hr]
  simp (disch := decide) only [assert_of_true,pure_bind]
  rfl

theorem validationCS (o : InterruptBuffer.Ordered inst) (hw : UserState.Hardware inst i t)
    (ldtr : t.LDTR = mkNullSeg false) (stack : t.SS.is_stack = some true)
    (sel : Segment_Selector) (rf : Exception_Info) (a : Addr) {w : Int}
    (width : w = 16 ∨ w = 32 ∨ w = 64) :
    (Emulate_Stack_Return_Validation_Fault .IRET_Header sel rf t.SS a w).run t =
      (.error (.raised (.Exception_Info rf)),t) := by
  obtain ⟨el,test⟩ := eligible hw stack a width (.inr rfl)
  obtain ⟨r,run,gp⟩ := (csCheck hw.cpl sel).bind (fun _ => (linearCheck hw ldtr sel).bind
    (fun _ => GpOrOk.ok (m := (pure () : Walk.Action Unit)) rfl))
  have size : (w == 16 || w == 32 || w == 64) = true := by
    rcases width with rfl | rfl | rfl <;> rfl
  unfold Emulate_Stack_Return_Validation_Fault
  simp only [size,assert_of_true,pure_bind]
  by_cases pf : rf.vector = PF_Exception
  · simp only [pf,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
    spec_bind_with test
    cases el
    · rfl
    · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
      cases r with
      | ok v =>
        refine (specM_bind_run _ _ (specM_tryCatch_run _ _ run)).trans ?_
        rfl
      | error e =>
        obtain ⟨code,rfl⟩ := gp _ rfl
        refine specM_bind_run_error _ _ ((tryCatch_error _ _ run).trans ?_)
        dsimp only
        simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
        spec_bind_rfl
        spec_bind_with (select_false o _ _ _ rf pf code)
        rfl
  · have ne : (rf.vector != PF_Exception) = true := bne_iff_ne.mpr pf
    simp only [ne,↓reduceIte]
    rfl

end Kernel.Proofs.Direct.UserInstr.Iret
