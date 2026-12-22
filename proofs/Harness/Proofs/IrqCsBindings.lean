import Harness.Proofs.IrqCsFixed

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace JobChannel.HTTPS.Agent.Low.Irq.CsRefresh

open X86 X86.Machine X86.Runtime X86.Helpers Kernel.Spec.Platform Kernel.Spec.Layout
open scoped X86.Machine.Hardware

section
variable (L : LayoutConfig) (sb : StaticPlatformBindings) (tsc : BitVec 64)

theorem dazStable (hv : IrqBindings L sb) (x : MXCSR_Type) :
    letI := mkStepBindings sb tsc
    Stable (Read_MXCSR_DAZ16.Binding.call x) := by
  intro s t pair
  change ∃ u, (sb.daz16.call x).run t =
    (((sb.daz16.call x).run s).1, u) ∧ Aligned ((sb.daz16.call x).run s).2 u
  rw [hv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 s x, hv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 t x]
  exact ⟨t, rfl, pair⟩

theorem ftzStable (hv : IrqBindings L sb) (x : MXCSR_Type) :
    letI := mkStepBindings sb tsc
    Stable (Read_MXCSR_FTZ16.Binding.call x) := by
  intro s t pair
  change ∃ u, (sb.ftz16.call x).run t =
    (((sb.ftz16.call x).run s).1, u) ∧ Aligned ((sb.ftz16.call x).run s).2 u
  rw [hv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s x, hv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t x]
  exact ⟨t, rfl, pair⟩

end

theorem readStable [MemoryType.Config] {ε : Type} (x : BitVec 64) :
    Stable (Bindings.PhysicalAccess.readPhysicalByte (exception := ε) x) := by
  apply Stable.frame
  · intro s c
    unfold Bindings.PhysicalAccess.readPhysicalByte
    have same : Bindings.MemoryType.smrrBlocked {s with CS := c} x =
        Bindings.MemoryType.smrrBlocked s x := rfl
    simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, StateT.bind, get, getThe,
      MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map,
      StateT.map, StateT.get, pure, ExceptT.bindCont, StateT.pure, Except.mapError, same]
    cases Bindings.MemoryType.smrrBlocked s x with
    | error => rfl
    | ok flag => cases flag <;> cases PhysicalMemory.read s.external x <;> rfl
  · intro s
    unfold Bindings.PhysicalAccess.readPhysicalByte
    simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, StateT.bind, get, getThe,
      MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map,
      StateT.map, StateT.get, pure, ExceptT.bindCont, StateT.pure, Except.mapError]
    cases Bindings.MemoryType.smrrBlocked s x with
    | error => rfl
    | ok flag => cases flag <;> cases PhysicalMemory.read s.external x <;> rfl

theorem writeStable [MemoryType.Config] {ε : Type} (x : BitVec 64) (value : UInt8) :
    Stable (Bindings.PhysicalAccess.writePhysicalByte (exception := ε) x value) := by
  apply Stable.frame
  · intro s c
    unfold Bindings.PhysicalAccess.writePhysicalByte
    have same : Bindings.MemoryType.smrrBlocked {s with CS := c} x =
        Bindings.MemoryType.smrrBlocked s x := rfl
    simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, StateT.bind, get, getThe,
      MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map,
      StateT.map, StateT.get, pure, ExceptT.bindCont, StateT.pure, Except.mapError, set, same]
    cases Bindings.MemoryType.smrrBlocked s x with
    | error => rfl
    | ok flag => cases flag <;> cases PhysicalMemory.read s.external x <;> rfl
  · intro s
    unfold Bindings.PhysicalAccess.writePhysicalByte
    simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, StateT.bind, get, getThe,
      MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map,
      StateT.map, StateT.get, pure, ExceptT.bindCont, StateT.pure, Except.mapError, set]
    cases Bindings.MemoryType.smrrBlocked s x with
    | error => rfl
    | ok flag => cases flag <;> cases PhysicalMemory.read s.external x <;> rfl

theorem pageStable [MemoryType.Config] (x : BitVec 64) (kind : Memory_Type)
    (level : Paging_Level_Type) (value : BitVec 8) :
    Stable (Physical_Mem_Write_PTW.Binding.call x kind level value) :=
  writeStable x (UInt8.ofNat value.toNat)

theorem msrStable (addr : Int) (value : BitVec 64) :
    Stable (msrCommitBinding.call addr value) := by
  apply Stable.frame
  all_goals
    intros
    unfold msrCommitBinding
    simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, StateT.bind,
      get, getThe, MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift,
      Functor.map, StateT.map, StateT.get, pure, ExceptT.bindCont, set]
    repeat' (first | rfl | split | dsimp only)

end JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
