import Harness.Proofs.IrqOracleFixed

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace JobChannel.HTTPS.Agent.Low.IrqOracle

open X86 X86.Machine X86.Runtime X86.Helpers Kernel.Spec.Platform Kernel.Spec.Layout
open scoped X86.Machine.Hardware

section
variable (L : LayoutConfig) (sb : StaticPlatformBindings) (tsc : BitVec 64)

theorem dazStable (hv : IrqBindings L sb) (x : MXCSR_Type) :
    letI := mkStepBindings sb tsc
    Stable (Read_MXCSR_DAZ16.Binding.call x) := by
  apply Stable.commutes
  intro s v
  change (sb.daz16.call x).run (putHistory v s) =
    (((sb.daz16.call x).run s).1, putHistory v ((sb.daz16.call x).run s).2)
  rw [hv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 s x, hv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 (putHistory v s) x]

theorem ftzStable (hv : IrqBindings L sb) (x : MXCSR_Type) :
    letI := mkStepBindings sb tsc
    Stable (Read_MXCSR_FTZ16.Binding.call x) := by
  apply Stable.commutes
  intro s v
  change (sb.ftz16.call x).run (putHistory v s) =
    (((sb.ftz16.call x).run s).1, putHistory v ((sb.ftz16.call x).run s).2)
  rw [hv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s x, hv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (putHistory v s) x]

end

theorem writeStable [MemoryType.Config] {ε : Type} (x : BitVec 64) (value : UInt8) :
    Stable (Bindings.PhysicalAccess.writePhysicalByte (exception := ε) x value) := by
  apply Stable.commutes
  intro s v
  have same : Bindings.MemoryType.smrrBlocked (putHistory v s) x =
      Bindings.MemoryType.smrrBlocked s x := rfl
  have ext : (putHistory v s).external = s.external := rfl
  unfold Bindings.PhysicalAccess.writePhysicalByte
  simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, StateT.bind, get, getThe,
    MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map,
    StateT.map, StateT.get, pure, ExceptT.bindCont, StateT.pure, Except.mapError, set, same, ext]
  repeat' (first | rfl | split | dsimp only)

theorem pageStable [MemoryType.Config] (x : BitVec 64) (kind : Memory_Type)
    (level : Paging_Level_Type) (value : BitVec 8) :
    Stable (Physical_Mem_Write_PTW.Binding.call x kind level value) :=
  writeStable x (UInt8.ofNat value.toNat)

theorem msrStable (addr : Int) (value : BitVec 64) :
    Stable (msrCommitBinding.call addr value) := by
  apply Stable.commutes
  intro s v
  unfold msrCommitBinding
  simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, StateT.bind,
    get, getThe, MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift,
    Functor.map, StateT.map, StateT.get, pure, ExceptT.bindCont, set]
  repeat' (first | rfl | split | dsimp only)

end JobChannel.HTTPS.Agent.Low.IrqOracle
