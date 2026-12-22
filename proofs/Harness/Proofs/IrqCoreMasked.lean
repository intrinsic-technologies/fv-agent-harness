import Harness.Proofs.IrqCoreTransportDecode
import X86Proofs.Step.Wrapper

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.IrqTransport
open X86 X86.Machine X86.Helpers X86.Runtime X86Proofs
open Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Spec
open scoped X86.Machine.Hardware

section Poll
variable {σ : Type}
def clearSti (s : X86.State σ) : X86.State σ :=
  { s with Event_Blocked := { s.Event_Blocked with STI_BLOCKING := false } }

private theorem ite_specM_apply {ε ρ α : Type} (c : Prop) [Decidable c]
    (f g : X86.Runtime.SpecM ε ρ α) (a : ρ) :
    (if c then f else g) a = if c then f a else g a := by
  split <;> rfl

private theorem ite_bool_eq {α : Type} (b : Bool) (x y z : α) (h1 : b = true → x = z)
    (h2 : b = false → y = z) : (if b = true then x else y) = z := by
  cases b
  · exact h2 rfl
  · exact h1 rfl

variable [PhysicalMemory σ] [Bindings] [Translate_Linear_To_Physical.Semantics σ]
  [Handle_Vectored_Event.Semantics σ]

theorem handleAsynchronousEvent_run_noEvent (s : X86.State σ) (he : s.Current_Event = .No_Event) :
    Handle_Asynchronous_Event.run s = (.ok false, clearSti s) := by
  unfold Handle_Asynchronous_Event
  rw [accelerated_eq_self]
  simp only [Handle_Asynchronous_Event.source, X86.RFLAGS.IF, X86.Event_Blocked.setSTI_BLOCKING]
  simp [get, getThe, liftM, bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind,
    ExceptT.bindCont, MonadStateOf.get, monadLift, MonadLift.monadLift, pure, ExceptT.pure,
    StateT.pure, StateT.get, ExceptT.lift, Functor.map, StateT.map, Bind.bind, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, he, x86_runtime, HOr.hOr, OrOp.or, strictOr,
    HAnd.hAnd, AndOp.and, strictAnd]
  rw [← he]
  rfl

theorem handleAsynchronousEvent_run_interruptMasked (s : X86.State σ)
    (he : s.Current_Event = .Interrupt_Event) (hif : s.RFLAGS.extractLsb' 9 1 = 0#1) :
    Handle_Asynchronous_Event.run s = (.ok false, clearSti s) := by
  unfold Handle_Asynchronous_Event
  rw [accelerated_eq_self]
  simp only [Handle_Asynchronous_Event.source, X86.RFLAGS.IF, X86.Event_Blocked.setSTI_BLOCKING]
  simp [get, getThe, liftM, bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind,
    ExceptT.bindCont, MonadStateOf.get, monadLift, MonadLift.monadLift, pure, ExceptT.pure,
    StateT.pure, StateT.get, ExceptT.lift, Functor.map, StateT.map, Bind.bind, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, he, x86_runtime, HOr.hOr, OrOp.or, strictOr,
    HAnd.hAnd, AndOp.and, strictAnd]
  refine (ite_specM_apply _ _ _ _).trans ?_
  refine ite_bool_eq _ _ _ _ (fun _ => ?_) (fun _ => ?_)
  · simp [StateT.map, StateT.modifyGet, StateT.bind, bind, pure]
    rw [← he]
    rfl
  · simp [bind, StateT.bind, ExceptT.bindCont, pure, StateT.pure, StateT.get, StateT.map,
      Bind.bind, StateT.modifyGet, x86_runtime, hif]
    rw [← he]
    rfl

end Poll

def deferAction : SpecM X86.Exception ICpu Bool := do
  modify clearSti
  pure false

open Lean Meta Elab Term in
elab "irqDeferPoll% " raw:term:max : term => do
  let step ← elabTerm raw none
  synthesizeSyntheticMVarsNoPostponing
  let some body ← delta? (← instantiateMVars step)
    | throwError "expected the CPU step"
  return body.replace fun e =>
    if e.isAppOf ``X86.Helpers.Handle_Asynchronous_Event then some (mkConst ``deferAction)
    else none

def ordinaryAction [Bindings] : PartialSpecM X86.Exception ICpu Unit :=
  irqDeferPoll% (X86.Helpers.Step (σ := Uart.Bus))

irq_transport_actions deferAction, ordinaryAction

private theorem bindEq {ε ρ α β : Type} {a a' : PartialSpecM ε ρ α}
    (b : α → PartialSpecM ε ρ β) {s : ρ} (h : a.run s = a'.run s) :
    (a >>= b).run s = (a' >>= b).run s := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind, ExceptT.bindCont] at *
  rw [h]

private theorem catchEq {ε ρ α : Type} {a a' : PartialSpecM ε ρ α}
    (handler : Runtime.Error ε → PartialSpecM ε ρ α) {s : ρ}
    (h : a.run s = a'.run s) :
    (tryCatch a handler).run s = (tryCatch a' handler).run s := by
  simp only [tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch,
    ExceptT.run, ExceptT.mk, Bind.bind, StateT.bind] at *
  rw [h]

theorem step_eq_ordinary [Bindings] (s : ICpu)
    (poll : Handle_Asynchronous_Event.run (resetStepFields s) =
      (.ok false, clearSti (resetStepFields s))) :
    X86.Helpers.Step.run s = ordinaryAction.run s := by
  unfold X86.Helpers.Step ordinaryAction
  simp only [partialSpecM_get_bind_run, partialSpecM_modify_bind_run,
    partialSpecM_liftTotal_modify_bind_run, X86.Concurrent_Exception.setvalid,
    X86.Default_Error_Code.assign, x86_runtime, pure_bind]
  refine bindEq _ (catchEq _ (bindEq _ (congrArg some ?_)))
  exact poll

theorem runMasked {L : LayoutConfig} {sb : StaticPlatformBindings} (tsc : BitVec 64)
    (valid : IrqBindings L sb) {s t : ICpu}
    (poll : letI := mkStepBindings sb tsc
      Handle_Asynchronous_Event.run (resetStepFields s) = (.ok false, clearSti (resetStepFields s)))
    (masked : s.RFLAGS.extractLsb' 9 1 = 0#1) (v : Int)
    {r : Except (Runtime.Error X86.Exception) Unit}
    (run : letI := mkStepBindings sb tsc
           X86.Helpers.Step.run s = some (r,t)) :
    letI := mkStepBindings sb tsc
    X86.Helpers.Step.run (putEvent (.Interrupt_Event,v) s) =
      some (r,putEvent (.Interrupt_Event,v) t) := by
  letI := mkStepBindings sb tsc
  change X86.Helpers.Step.run s = some (r,t) at run
  change X86.Helpers.Step.run (putEvent (.Interrupt_Event,v) s) = _
  rw [step_eq_ordinary _ poll] at run
  rw [step_eq_ordinary (putEvent (.Interrupt_Event,v) s) (handleAsynchronousEvent_run_interruptMasked _ rfl masked)]
  have stable : PartialStable ordinaryAction :=
    Checked.JobChannel.HTTPS.Agent.Low.IrqTransport.ordinaryAction L sb tsc valid
  exact stable s ((.Interrupt_Event,v),none) r t run

theorem stepMasked {L : LayoutConfig} {sb : StaticPlatformBindings} (tsc : BitVec 64)
    (valid : IrqBindings L sb) {s t : ICpu}
    (pending : s.Current_Event = .No_Event ∨ s.Current_Event = .Interrupt_Event)
    (masked : s.RFLAGS.extractLsb' 9 1 = 0#1) (v : Int)
    (step : letI := mkStepBindings sb tsc
      X86.Machine.step s = some (.next t)) :
    letI := mkStepBindings sb tsc
    X86.Machine.step (putEvent (.Interrupt_Event,v) s) =
      some (.next (putEvent (.Interrupt_Event,v) t)) := by
  letI := mkStepBindings sb tsc
  have poll : Handle_Asynchronous_Event.run (resetStepFields s) =
      (.ok false, clearSti (resetStepFields s)) := by
    rcases pending with none | irq
    · exact handleAsynchronousEvent_run_noEvent _ none
    · exact handleAsynchronousEvent_run_interruptMasked _ irq masked
  change X86.Machine.step s = some (.next t) at step
  change X86.Machine.step (putEvent (.Interrupt_Event,v) s) = _
  unfold X86.Machine.step at step ⊢
  obtain ⟨⟨r,u⟩, run, eq⟩ := Option.map_eq_some_iff.mp step
  refine Option.map_eq_some_iff.mpr ⟨(r,putEvent (.Interrupt_Event,v) u),
    runMasked tsc valid poll masked v run, ?_⟩
  cases r with
  | ok => cases eq; rfl
  | error err => cases err <;> cases eq

end JobChannel.HTTPS.Agent.Low.IrqTransport
