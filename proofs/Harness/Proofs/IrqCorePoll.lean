import Harness.Proofs.IrqCoreLatchDecode
import X86Proofs.Step.Wrapper

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
namespace JobChannel.HTTPS.Agent.Low.IrqLatch
open X86Proofs X86 X86.Machine X86.Helpers X86.Runtime Kernel.Spec.Platform Kernel.Spec.Layout
open scoped X86.Machine.Hardware

private theorem byTest (s t : ICpu) (c : Prop) [Decidable c]
    (f g : X86.Runtime.SpecM X86.Exception ICpu Bool)
    (take : c → Effect s (f t).2) (skip : ¬ c → Effect s (g t).2) :
    Effect s ((if c then f else g) t).2 := by
  split
  · exact take ‹_›
  · exact skip ‹_›

private theorem cleared (s : ICpu) :
    Effect s {s with Current_Event := .No_Event, Event_Blocked := {s.Event_Blocked with STI_BLOCKING := false}} :=
  ⟨fun h => Asynchronous_Event_Type.noConfusion
    (show Asynchronous_Event_Type.No_Event = .NMI_Event from h),
   fun a b => Bool.noConfusion (a.symm.trans b),fun _ h => ⟨h,rfl⟩,fun _ h => h,[],rfl,rfl⟩

private def monitored (s : ICpu) : ICpu :=
  {s with
    «Monitor::Is_Armed» := false
    «Monitor::Address» := 0
    «Monitor::Is_User_Monitor» := false
    Thread_Status := if s.Thread_Status == .THREAD_MWAITING then .THREAD_ACTIVE else s.Thread_Status}

private theorem monitor (s t : ICpu) (f : Unit → X86.Runtime.SpecM X86.Exception ICpu Bool)
    (post : Effect s (f () (monitored t)).2) :
    Effect s ((Monitor.Clear_FSM >>= f) t).2 := by
  have eq : Monitor.Clear_FSM.run t = (.ok (),monitored t) := by
    simp only [Monitor.Clear_FSM, X86.«Monitor::Address».assign]
    simp [get, getThe, liftM, bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind,
      ExceptT.bindCont, MonadStateOf.get, monadLift, MonadLift.monadLift, pure, ExceptT.pure,
      StateT.pure, StateT.get, ExceptT.lift, Functor.map, StateT.map, Bind.bind, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, x86_runtime, monitored]
    split <;> rfl
  change Effect s (ExceptT.run (Monitor.Clear_FSM >>= f) t).2
  rw [specM_bind_run _ _ eq]
  exact post

theorem Checked.X86.Helpers.Reset_Events (L : LayoutConfig) (sb : StaticPlatformBindings)
    (tsc : BitVec 64) (_valid : IrqBindings L sb) :
    letI := mkStepBindings sb tsc
    Keeps Reset_Events := by
  intro s
  exact ⟨fun h => Asynchronous_Event_Type.noConfusion (show Asynchronous_Event_Type.No_Event = .NMI_Event from h),fun _ h => Bool.noConfusion h,fun _ h => ⟨h,rfl⟩,fun _ h => h,[],rfl,rfl⟩

irq_latch_actions Reset_Core, Enter_SMM, Unimplemented_Feature

theorem Checked.X86.Helpers.Handle_Asynchronous_Event (L : LayoutConfig)
    (sb : StaticPlatformBindings) (tsc : BitVec 64) (valid : IrqBindings L sb) :
    letI := mkStepBindings sb tsc
    Keeps Handle_Asynchronous_Event := by
  letI := mkStepBindings sb tsc
  have take := Checked.X86.Helpers.Take_Interrupt L sb tsc valid
  have reset := Checked.X86.Helpers.Reset_Core L sb tsc valid
  intro s
  unfold _root_.X86.Helpers.Handle_Asynchronous_Event
  rw [accelerated_eq_self]
  simp only [_root_.X86.Helpers.Handle_Asynchronous_Event.source, _root_.X86.RFLAGS.IF, _root_.X86.Event_Blocked.setSTI_BLOCKING,
    X86.Event_Blocked.setNMI_BLOCKED]
  simp [get, getThe, liftM, bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind,
    ExceptT.bindCont, MonadStateOf.get, monadLift, MonadLift.monadLift, pure, ExceptT.pure,
    StateT.pure, StateT.get, ExceptT.lift, Functor.map, StateT.map, Bind.bind, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, x86_runtime, HOr.hOr, OrOp.or, strictOr,
    HAnd.hAnd, AndOp.and, strictAnd]
  refine byTest _ _ _ _ _ (fun _ => Effect.same s) (fun _ => ?_)
  simp [StateT.map, StateT.bind, StateT.get, bind, pure, ExceptT.bindCont]
  refine byTest _ _ _ _ _ (fun _ => Effect.same s) (fun _ => ?_)
  refine byTest _ _ _ _ _ (fun he => ?_) (fun _ => ?_)
  · simp only [he]
    exact cleared s
  simp [StateT.map, StateT.bind, StateT.get, bind, pure, ExceptT.bindCont]
  refine byTest _ _ _ _ _ (fun _ => cleared s) (fun _ => ?_)
  let t := monitored {s with Current_Event := .No_Event, Event_Blocked := {s.Event_Blocked with STI_BLOCKING := false}}
  have hold : Effect s t := cleared s
  refine monitor _ _ _ ?_
  cases he : s.Current_Event with
  | No_Event | Asynchronous_Machine_Check_Event | Synchronous_Machine_Check_Event
  | MONITOR_Wake_Event => exact hold
  | Reset_Event => exact hold.trans (Keeps.bind (reset true) (fun _ => Keeps.ret true) t)
  | Init_Event => exact hold.trans (Keeps.bind (reset false) (fun _ => Keeps.ret true) t)
  | SMI_Event | PSMI_Event => exact hold
  | NMI_Event =>
    let u := {t with Event_Blocked := {t.Event_Blocked with NMI_BLOCKED := true}}
    have none : u.Current_Event ≠ .NMI_Event := by
      change Asynchronous_Event_Type.No_Event ≠ .NMI_Event
      decide
    have beginHandler : Effect s u :=
      ⟨fun _ => he,fun _ _ => ⟨he,none⟩,fun _ h => ⟨h,rfl⟩,fun _ h => h,[],rfl,rfl⟩
    exact beginHandler.trans ((take .Non_Maskable_Interrupt 2 u.RIP).bind
      (fun _ => (Keeps.update (fun v => {v with Thread_Status := .THREAD_ACTIVE})
        (fun v => Effect.same v)).bind (fun _ => Keeps.ret true)) u)
  | Interrupt_Event =>
    refine byTest _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
    · exact ⟨fun h => Asynchronous_Event_Type.noConfusion
        (show Asynchronous_Event_Type.Interrupt_Event = .NMI_Event from h),
        fun a b => Bool.noConfusion (a.symm.trans b),fun _ h => ⟨h,rfl⟩,fun _ h => h,[],rfl,rfl⟩
    · let u := {t with Thread_Status := Thread_Status_Type.THREAD_ACTIVE}
      exact hold.trans ((take .External_Interrupt u.Interrupt_Vector u.RIP).bind
        (fun _ => Keeps.ret true) u)

theorem Checked.X86.Helpers.Handle_Asynchronous_Event.source (L : LayoutConfig)
    (sb : StaticPlatformBindings) (tsc : BitVec 64) (valid : IrqBindings L sb) :
    letI := mkStepBindings sb tsc
    Keeps _root_.X86.Helpers.Handle_Asynchronous_Event.source :=
  Checked.X86.Helpers.Handle_Asynchronous_Event L sb tsc valid

irq_latch_actions _root_.X86.Helpers.Step

end JobChannel.HTTPS.Agent.Low.IrqLatch
