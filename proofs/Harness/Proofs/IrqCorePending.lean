import Harness.Proofs.IrqCoreParts

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
namespace JobChannel.HTTPS.Agent.Low.IrqAnchor
open X86Proofs X86 X86.Machine X86.Helpers X86.Runtime Kernel.Spec.Platform Kernel.Spec.Layout
open scoped X86.Machine.Hardware

abbrev Reply := Except (Runtime.Error X86.Exception) Bool

def clearEvent (s : ICpu) : ICpu := {s with Current_Event := .No_Event}
def Polled (s : ICpu) (p : Reply × ICpu) : Prop :=
  p = (.ok false,IrqTransport.clearSti s) ∨
    (p.1 ≠ .ok false ∧ Effect (clearEvent s) p.2)

def PolledLatch (s : ICpu) (p : Reply × ICpu) : Prop :=
  p = (.ok false,IrqTransport.clearSti s) ∨
    (p.1 ≠ .ok false ∧ Effect (clearEvent s) p.2 ∧
      (p.2.Event_Blocked.NMI_BLOCKED = true ∨ ∃ msg, p.1 = .error (.externalFailure msg)))

private theorem byTest (s t : ICpu) (c : Prop) [Decidable c]
    (f g : X86.Runtime.SpecM X86.Exception ICpu Bool)
    (take : c → PolledLatch s (f t)) (skip : ¬ c → PolledLatch s (g t)) :
    PolledLatch s ((if c then f else g) t) := by
  split
  · exact take ‹_›
  · exact skip ‹_›

private def monitored (s : ICpu) : ICpu :=
  {s with
    «Monitor::Is_Armed» := false
    «Monitor::Address» := 0
    «Monitor::Is_User_Monitor» := false
    Thread_Status := if s.Thread_Status == .THREAD_MWAITING then .THREAD_ACTIVE else s.Thread_Status}

private theorem monitor (s t : ICpu) (f : Unit → X86.Runtime.SpecM X86.Exception ICpu Bool)
    (post : PolledLatch s (f () (monitored t))) :
    PolledLatch s ((Monitor.Clear_FSM >>= f) t) := by
  have eq : Monitor.Clear_FSM.run t = (.ok (),monitored t) := by
    simp only [Monitor.Clear_FSM, X86.«Monitor::Address».assign]
    simp [get, getThe, liftM, bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind,
      ExceptT.bindCont, MonadStateOf.get, monadLift, MonadLift.monadLift, pure, ExceptT.pure,
      StateT.pure, StateT.get, ExceptT.lift, Functor.map, StateT.map, Bind.bind, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, x86_runtime, monitored]
    split <;> rfl
  change PolledLatch s (ExceptT.run (Monitor.Clear_FSM >>= f) t)
  rw [specM_bind_run _ _ eq]
  exact post

theorem pollNmiLatch {L : LayoutConfig} {sb : StaticPlatformBindings}
    (tsc : BitVec 64) (valid : IrqBindings L sb) (s : ICpu) (he : s.Current_Event = .NMI_Event) :
    letI := mkStepBindings sb tsc
    PolledLatch s (Handle_Asynchronous_Event.run s) := by
  letI := mkStepBindings sb tsc
  have take := Checked.X86.Helpers.Take_Interrupt L sb tsc valid
  unfold _root_.X86.Helpers.Handle_Asynchronous_Event
  rw [accelerated_eq_self]
  simp only [_root_.X86.Helpers.Handle_Asynchronous_Event.source, _root_.X86.RFLAGS.IF, _root_.X86.Event_Blocked.setSTI_BLOCKING,
    X86.Event_Blocked.setNMI_BLOCKED]
  simp [get, getThe, liftM, bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind,
    ExceptT.bindCont, MonadStateOf.get, monadLift, MonadLift.monadLift, pure, ExceptT.pure,
    StateT.pure, StateT.get, ExceptT.lift, Functor.map, StateT.map, Bind.bind, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, x86_runtime, HOr.hOr, OrOp.or, strictOr,
    HAnd.hAnd, AndOp.and, strictAnd]
  refine byTest _ _ _ _ _ (fun _ => Or.inl rfl) (fun _ => ?_)
  simp [StateT.map, StateT.bind, StateT.get, bind, pure, ExceptT.bindCont]
  refine byTest _ _ _ _ _ (fun _ => Or.inl rfl) (fun _ => ?_)
  refine byTest _ _ _ _ _ (fun h => ?_) (fun _ => ?_)
  · rw [he] at h
    contradiction
  simp [StateT.map, StateT.bind, StateT.get, bind, pure, ExceptT.bindCont]
  refine byTest _ _ _ _ _ (fun _ => Or.inr ⟨by intro h; contradiction,rfl,Or.inr ⟨_,rfl⟩⟩) (fun _ => ?_)
  let t := monitored {s with Current_Event := .No_Event, Event_Blocked := {s.Event_Blocked with STI_BLOCKING := false}}
  refine monitor _ _ _ ?_
  rw [he]
  let u := {t with Event_Blocked := {t.Event_Blocked with NMI_BLOCKED := true}}
  have hold : Effect (clearEvent s) u := rfl
  have set : IrqSlice.Effect u ((Take_Interrupt .Non_Maskable_Interrupt 2 u.RIP >>=
      (fun _ => do modify fun v => {v with Thread_Status := .THREAD_ACTIVE}; pure true)).run u).2 :=
    ((IrqSlice.Checked.X86.Helpers.Take_Interrupt L sb tsc valid .Non_Maskable_Interrupt 2 u.RIP).bind
      (fun _ => (IrqSlice.Keeps.update (fun v => {v with Thread_Status := .THREAD_ACTIVE})
        (fun v => IrqSlice.Effect.same v)).bind (fun _ => IrqSlice.Keeps.ret true)) u)
  refine Or.inr ⟨?_,hold.trans ((take .Non_Maskable_Interrupt 2 u.RIP).bind
    (fun _ => (Keeps.update (fun v => {v with Thread_Status := .THREAD_ACTIVE})
      (fun v => Effect.same v)).bind (fun _ => Keeps.ret true)) u),Or.inl set.1⟩
  change (ExceptT.run (Take_Interrupt .Non_Maskable_Interrupt 2 u.RIP >>=
    (fun _ => do modify fun v => {v with Thread_Status := .THREAD_ACTIVE}; pure true)) u).1 ≠ .ok false
  cases ht : (Take_Interrupt (σ := Kernel.Spec.Uart.Bus) .Non_Maskable_Interrupt 2 u.RIP).run u with
  | mk r v =>
    cases r with
    | ok _ =>
      rw [specM_bind_run _ _ ht]
      change (Except.ok true : Reply) ≠ .ok false
      intro bad
      cases bad
    | error err =>
      simp only [Bind.bind,ExceptT.bind,ExceptT.run,ExceptT.mk,StateT.bind,ExceptT.bindCont] at ht ⊢
      rw [ht]
      intro bad
      contradiction

theorem pollNmi {L : LayoutConfig} {sb : StaticPlatformBindings}
    (tsc : BitVec 64) (valid : IrqBindings L sb) (s : ICpu) (he : s.Current_Event = .NMI_Event) :
    letI := mkStepBindings sb tsc
    Polled s (Handle_Asynchronous_Event.run s) := by
  rcases pollNmiLatch tsc valid s he with eq|⟨stop,effect,_⟩
  · exact Or.inl eq
  · exact Or.inr ⟨stop,effect⟩

section
variable {σ : Type}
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

theorem pollBlocked (s : X86.State σ)
    (he : s.Current_Event = .NMI_Event) (blocked : s.Event_Blocked.NMI_BLOCKED = true) :
    Handle_Asynchronous_Event.run s = (.ok false, IrqTransport.clearSti s) := by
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
      Bind.bind, StateT.modifyGet, x86_runtime, blocked]
    rw [← he,← blocked]
    rfl

end

end JobChannel.HTTPS.Agent.Low.IrqAnchor
