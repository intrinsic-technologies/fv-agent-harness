import Harness.Proofs.IrqCoreLocksRules

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
namespace JobChannel.HTTPS.Agent.Low.IrqLocks
open IrqLatch (ICpu IrqBindings)
open X86Proofs X86 X86.Machine X86.Helpers X86.Runtime Kernel.Spec.Platform Kernel.Spec.Layout
open scoped X86.Machine.Hardware

check_locks IrqLatch.partialLoop, IrqLatch.PartialKeeps.handle, IrqLatch.PartialKeeps.branch,
  IrqLatch.PartialKeeps.read, IrqLatch.PartialKeeps.lift, IrqLatch.PartialKeeps.check,
  IrqLatch.PartialKeeps.ret, IrqLatch.PartialKeeps.fail, IrqLatch.Keeps.bind,
  IrqLatch.Keeps.update, IrqLatch.Keeps.ret

theorem unblock : Keeps (Event_Blocked.setNMI_BLOCKED (σ := Kernel.Spec.Uart.Bus) false) :=
  fun s => Effect.same s

theorem btf : Keeps (IA32_DEBUGCTL.setBTF (σ := Kernel.Spec.Uart.Bus) 0) := by
  intro s h
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_,h.2.2.2.2.2⟩
  change X86.Runtime.setSlice s.IA32_DEBUGCTL 1 1 0 = _
  rw [h.2.2.2.2.1]
  rfl

theorem lbr : Keeps (IA32_DEBUGCTL.setLBR (σ := Kernel.Spec.Uart.Bus) 0) := by
  intro s h
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_,h.2.2.2.2.2⟩
  change X86.Runtime.setSlice s.IA32_DEBUGCTL 0 1 0 = _
  rw [h.2.2.2.2.1]
  rfl

open Lean.Order
open PartialKeeps

theorem handleException
    [Get_CPUID_Value.Binding Kernel.Spec.Uart.Bus] [Handle_Vectored_Event.Semantics Kernel.Spec.Uart.Bus]
    [Accelerate (Is_64Bit_Code_Segment.source (σ := Kernel.Spec.Uart.Bus))]
    (cpu : Keeps CPUID_LAM)
    (mode : Keeps In_64Bit_Mode)
    (canon : ∀ x, Keeps (Set_Canonical_Wrt_Paging_Mode x))
    (multiple : ∀ x y, Keeps (Handle_Multiple_Exceptions x y))
    (event : ∀ v e ip, Keeps
      (Handle_Vectored_Event.interpreted .Hardware_Exception v e ip)) :
    ∀ v la e, PartialKeeps (Handle_Exception v la e) := by
  refine Handle_Exception.fixpoint_induct
    (fun k => ∀ v la e, PartialKeeps (k v la e))
    (admissible_pi_apply _ (fun _ => admissible_pi_apply _ (fun _ =>
      admissible_pi_apply _ (fun _ => admissibleEffect)))) ?_
  intro k ih v la e
  dsimp only
  repeat' first
    | with_reducible apply PartialKeeps.bind <;> intros
    | with_reducible apply PartialKeeps.handle <;> intros
    | with_reducible apply PartialKeeps.branch <;> intros
    | with_reducible apply PartialKeeps.lift
    | with_reducible exact PartialKeeps.read
    | with_reducible exact PartialKeeps.check _
    | with_reducible exact PartialKeeps.ret _
    | with_reducible exact PartialKeeps.fail _
    | with_reducible exact ih _ _ _
    | with_reducible exact cpu
    | with_reducible exact mode
    | with_reducible exact canon _
    | with_reducible exact multiple _ _
    | with_reducible exact event _ _ _
    | exact btf
    | exact lbr
    | exact fun s => Effect.same s
    | split

theorem Checked.X86.IA32_DEBUGCTL.setBTF (_L : LayoutConfig) (_sb : StaticPlatformBindings)
    (_tsc : BitVec 64) (_valid : IrqBindings _L _sb) (_val : Runtime.Bit) :
    Keeps (IA32_DEBUGCTL.setBTF 0) := btf

theorem Checked.X86.Event_Blocked.setVIRT_NMI_BLOCKED (_L : LayoutConfig) (_sb : StaticPlatformBindings)
    (_tsc : BitVec 64) (_valid : IrqBindings _L _sb) (_val : Bool) :
    Keeps (Event_Blocked.setVIRT_NMI_BLOCKED false) :=
  fun _ h => ⟨h.1,h.2.1,h.2.2.1,rfl,h.2.2.2.2⟩

theorem Checked.X86.Helpers.Reset_Events (_L : LayoutConfig) (_sb : StaticPlatformBindings)
    (_tsc : BitVec 64) (_valid : IrqBindings _L _sb) : Keeps Reset_Events :=
  fun _ h => ⟨rfl,rfl,rfl,rfl,h.2.2.2.2⟩

check_locks IrqLatch.Checked.X86.Helpers.Take_Interrupt, IrqLatch.Checked.X86.Helpers.Reset_Core

private theorem byTest (s t : ICpu) (c : Prop) [Decidable c]
    (f g : X86.Runtime.SpecM X86.Exception ICpu Bool)
    (take : c → Effect s (f t).2) (skip : ¬ c → Effect s (g t).2) :
    Effect s ((if c then f else g) t).2 := by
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
    (post : Effect s (f () (monitored t)).2) :
    Effect s ((Monitor.Clear_FSM >>= f) t).2 := by
  have eq : Monitor.Clear_FSM.run t = (.ok (),monitored t) := by
    simp only [Monitor.Clear_FSM, X86.«Monitor::Address».assign]
    simp [get, getThe, liftM, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind,
      ExceptT.bindCont, MonadStateOf.get, monadLift, MonadLift.monadLift, pure, ExceptT.pure,
      StateT.pure, StateT.get, ExceptT.lift, Functor.map, StateT.map, Bind.bind, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, x86_runtime, monitored]
    split <;> rfl
  change Effect s (ExceptT.run (Monitor.Clear_FSM >>= f) t).2
  rw [specM_bind_run _ _ eq]
  exact post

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
  simp [get, getThe, liftM, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind,
    ExceptT.bindCont, MonadStateOf.get, monadLift, MonadLift.monadLift, pure, ExceptT.pure,
    StateT.pure, StateT.get, ExceptT.lift, Functor.map, StateT.map, Bind.bind, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, x86_runtime, HOr.hOr, OrOp.or, strictOr,
    HAnd.hAnd, AndOp.and, strictAnd]
  refine byTest _ _ _ _ _ (fun _ => Effect.same s) (fun _ => ?_)
  simp [StateT.map, StateT.bind, StateT.get, pure, ExceptT.bindCont]
  refine byTest _ _ _ _ _ (fun _ => Effect.same s) (fun _ => ?_)
  refine byTest _ _ _ _ _ (fun he => ?_) (fun _ => ?_)
  · simp only [he]
    exact Effect.same s
  simp [StateT.map, StateT.bind, StateT.get, pure, ExceptT.bindCont]
  refine byTest _ _ _ _ _ (fun _ => Effect.same s) (fun _ => ?_)
  let t := monitored {s with Current_Event := .No_Event, Event_Blocked := {s.Event_Blocked with STI_BLOCKING := false}}
  have hold : Effect s t := Effect.same s
  refine monitor _ _ _ ?_
  cases s.Current_Event with
  | No_Event | Asynchronous_Machine_Check_Event | Synchronous_Machine_Check_Event
  | MONITOR_Wake_Event => exact hold
  | Reset_Event => exact hold.trans (Keeps.bind (reset true) (fun _ => Keeps.ret true) t)
  | Init_Event => exact hold.trans (Keeps.bind (reset false) (fun _ => Keeps.ret true) t)
  | SMI_Event | PSMI_Event => exact hold
  | NMI_Event =>
    let u := {t with Event_Blocked := {t.Event_Blocked with NMI_BLOCKED := true}}
    have beginHandler : Effect s u := Effect.same s
    exact beginHandler.trans ((take .Non_Maskable_Interrupt 2 u.RIP).bind
      (fun _ => (Keeps.update (fun v => {v with Thread_Status := .THREAD_ACTIVE})
        (fun v => Effect.same v)).bind (fun _ => Keeps.ret true)) u)
  | Interrupt_Event =>
    refine byTest _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
    · exact Effect.same s
    · let u := {t with Thread_Status := Thread_Status_Type.THREAD_ACTIVE}
      exact hold.trans ((take .External_Interrupt u.Interrupt_Vector u.RIP).bind
        (fun _ => Keeps.ret true) u)

check_locks IrqLatch.Checked.X86.Helpers.Step

end JobChannel.HTTPS.Agent.Low.IrqLocks

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Harness.Spec.Runtime Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Statement
open Device
open scoped X86.Machine.Hardware

private theorem cleanBoot {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}
    {a : KernelArtifact} {m : Ram} (h : bootStateWithRam a w e m = some b) :
    IrqLocks.Clean b.cpu := by
  unfold bootStateWithRam at h
  split at h
  · contradiction
  split at h
  · contradiction
  cases h
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem ScheduledKernel.cleanLocks {r : KernelRun} (o : ScheduledKernel r) {k : Nat}
    (cov : r.Covered k) : IrqLocks.Clean (r.state k).cpu := by
  induction k with
  | zero =>
    exact cleanBoot (a := large) (w := r.world) (e := r.env) (b := r.initial)
      (m := Boot.backing r.world.layout r.world.bootHandoff.byte) r.boot.2.2
  | succ k ih =>
    have prev := ih (cov.mono (Nat.le_succ _))
    letI := binding r k
    obtain ⟨t,run,eq⟩ := o.rawStep cov
    have keep : IrqLocks.PartialKeeps X86.Helpers.Step :=
      IrqLocks.Checked.X86.Helpers.Step large.layout r.env.staticBindings (before r k).tsc
        ⟨r.boot.2.1.1,r.boot.2.1.2.2.1⟩
    have start : IrqLocks.Clean (stage r k) := by
      unfold stage
      rw [before_eq]
      rcases r.signals k with _|(_|_) <;> exact prev
    rw [eq]
    exact keep _ _ _ run start

end JobChannel.HTTPS.Agent.Low
