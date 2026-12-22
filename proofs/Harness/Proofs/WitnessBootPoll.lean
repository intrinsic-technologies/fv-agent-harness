import Harness.Proofs.IrqCoreDeferred

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Witness

open X86Proofs X86 X86.Machine X86.Helpers X86.Runtime Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Layout Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Guarantees Harness.Spec.Runtime Device Low
open scoped X86.Machine.Hardware

private def Takes (p : IrqAnchor.Reply × Cpu) := p.1 ≠ .ok false

private theorem branch (t : Cpu) (c : Prop) [Decidable c]
    (f g : X86.Runtime.SpecM X86.Exception Cpu Bool)
    (take : c → Takes (f t)) (skip : ¬ c → Takes (g t)) :
    Takes ((if c then f else g) t) := by
  split
  · exact take ‹_›
  · exact skip ‹_›

private theorem continues {α : Type} (a : X86.Runtime.SpecM X86.Exception Cpu α)
    (b : α → X86.Runtime.SpecM X86.Exception Cpu Bool) (s : Cpu)
    (next : ∀ x t, Takes ((b x) t)) : Takes ((a >>= b) s) := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.mk, StateT.bind, ExceptT.bindCont]
  cases h : a s with
  | mk q u =>
    cases q with
    | ok x => exact next x u
    | error err => exact fun bad => by contradiction

structure Unshadowed {σ : Type} (s : X86.State σ) : Prop where
  movss : s.Event_Blocked.MOVSS_BLOCKING = false
  singleStep : s.Debug_Single_Step_Trap_Detected = false
  taskSwitch : s.Debug_Task_Switch_Trap_Detected = false
  breakpoint : s.Debug_Breakpoint_Trap_Detected = false
  busLock : s.Debug_Bus_Lock_Trap_Detected = false

private structure Unblocked {σ : Type} (s : X86.State σ) : Prop extends Unshadowed s where
  nmi : s.Event_Blocked.NMI_BLOCKED = false

private theorem poll [Bindings] (s : Cpu) (he : s.Current_Event = .NMI_Event)
    (ok : Unblocked s) : Takes (Handle_Asynchronous_Event.run s) := by
  unfold Handle_Asynchronous_Event
  rw [accelerated_eq_self]
  simp only [Handle_Asynchronous_Event.source, X86.RFLAGS.IF, X86.Event_Blocked.setSTI_BLOCKING,
    X86.Event_Blocked.setNMI_BLOCKED]
  simp [get, getThe, liftM, bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind,
    ExceptT.bindCont, MonadStateOf.get, monadLift, MonadLift.monadLift, pure, ExceptT.pure,
    StateT.pure, StateT.get, ExceptT.lift, Functor.map, StateT.map, Bind.bind, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, x86_runtime, HOr.hOr, OrOp.or, strictOr,
    HAnd.hAnd, AndOp.and, strictAnd]
  refine branch _ _ _ _ (fun h => ?_) (fun _ => ?_)
  · simp [ok.singleStep,ok.taskSwitch,ok.breakpoint,ok.busLock] at h
  simp [StateT.map, StateT.bind, StateT.get, bind, pure, ExceptT.bindCont]
  refine branch _ _ _ _ (fun h => ?_) (fun _ => ?_)
  · simp [he,ok.nmi,ok.movss] at h
  refine branch _ _ _ _ (fun h => ?_) (fun _ => ?_)
  · rw [he] at h
    contradiction
  simp [StateT.map, StateT.bind, StateT.get, bind, pure, ExceptT.bindCont]
  refine branch _ _ _ _ (fun _ => fun h => by contradiction) (fun _ => ?_)
  refine continues _ _ _ (fun _ t => ?_)
  rw [he]
  refine continues _ _ _ (fun _ _ => ?_)
  change (Except.ok true : IrqAnchor.Reply) ≠ .ok false
  intro h; cases h

private theorem initial {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}
    {a : KernelArtifact} {m : Ram} (h : bootStateWithRam a w e m = some b) :
    b.cpu.CPL = 0 ∧ Unblocked b.cpu := by
  unfold bootStateWithRam at h
  split at h
  · contradiction
  split at h
  · contradiction
  cases h
  exact ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

private theorem interrupt_at {r : KernelRun} {k : Nat} (o : ScheduledKernel r)
    (cov : r.Covered (k+1)) (fire : r.signals k = some .nmi)
    (ok : Unblocked (r.state k).cpu) : NmiPair r k := by
  refine o.nmiPair cov ?_
  apply Classical.byContradiction
  intro denied
  letI := binding r k
  have event : (stage r k).Current_Event = .NMI_Event := by
    unfold stage
    rw [before_eq,fire]
    rfl
  have clear : Unblocked (resetStepFields (stage r k)) := by
    unfold stage
    rw [before_eq,fire]
    exact ⟨⟨ok.movss,ok.singleStep,ok.taskSwitch,ok.breakpoint,ok.busLock⟩,ok.nmi⟩
  exact poll (resetStepFields (stage r k)) event clear (congrArg Prod.fst (o.deferred cov denied))

theorem boot_interrupt {r : KernelRun} (o : ScheduledKernel r) (fire : r.signals 0 = some .nmi) :
    (r.state 0).cpu.CPL = 0 ∧ NmiPair r 0 := by
  have atZero : (r.state 0).cpu.CPL = 0 ∧ Unblocked (r.state 0).cpu :=
    initial (m := Boot.backing r.world.layout r.world.bootHandoff.byte)
      (a := large) (w := r.world) (e := r.env) (b := r.initial) r.boot.2.2
  have cov := covered_kernel (r := r) covered_zero atZero.1
  exact ⟨atZero.1,interrupt_at o cov fire atZero.2⟩

end JobChannel.HTTPS.Agent.Witness
