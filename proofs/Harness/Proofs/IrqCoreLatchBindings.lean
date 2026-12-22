import Harness.Proofs.IrqCoreLatchRules

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace JobChannel.HTTPS.Agent.Low.IrqLatch

open X86 X86.Machine X86.Runtime X86.Helpers Kernel.Spec.Platform Kernel.Spec.Layout
open scoped X86.Machine.Hardware

section
variable (L : LayoutConfig) (sb : StaticPlatformBindings) (tsc : BitVec 64)

theorem dazKeeps (hv : IrqBindings L sb) (x : MXCSR_Type) :
    letI := mkStepBindings sb tsc
    Keeps (Read_MXCSR_DAZ16.Binding.call x) := by
  intro s
  change Effect s ((sb.daz16.call x).run s).2
  rw [hv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 s x]
  exact Effect.same s

theorem ftzKeeps (hv : IrqBindings L sb) (x : MXCSR_Type) :
    letI := mkStepBindings sb tsc
    Keeps (Read_MXCSR_FTZ16.Binding.call x) := by
  intro s
  change Effect s ((sb.ftz16.call x).run s).2
  rw [hv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s x]
  exact Effect.same s

end

theorem effectWrite (s : ICpu) (x : BitVec 64) (value : UInt8) :
    Effect s {s with external := PhysicalMemory.write s.external x value} := by
  have ram : (PhysicalMemory.write s.external x value).ram = s.external.ram.insert x value := by
    simp only [PhysicalMemory.write]
    split <;> rfl
  have log : (PhysicalMemory.write s.external x value).storesRev =
      (x,value) :: s.external.storesRev := by
    simp only [PhysicalMemory.write]
    split <;> rfl
  refine ⟨id, fun a b => Bool.noConfusion (a.symm.trans b),?_,?_,[(x,value)],log,ram⟩
  · intro a none
    dsimp only at none ⊢
    rw [log] at none
    have ne : x ≠ a := fun h => none value (h ▸ List.mem_cons_self)
    rw [ram, Std.ExtHashMap.getElem?_insert,ite_eq_right (mt beq_iff_eq.mp ne)]
    exact ⟨fun b hb => none b (List.mem_cons_of_mem _ hb),rfl⟩
  · intro a live
    dsimp only
    rw [ram,Std.ExtHashMap.getElem?_insert]
    split
    · rfl
    · exact live

theorem writeKeeps [MemoryType.Config] {ε : Type} (x : BitVec 64) (value : UInt8) :
    Keeps (Bindings.PhysicalAccess.writePhysicalByte (exception := ε) x value) := by
  intro s
  unfold Bindings.PhysicalAccess.writePhysicalByte
  simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, StateT.bind, get, getThe,
    MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map,
    StateT.map, StateT.get, pure, ExceptT.bindCont, StateT.pure, Except.mapError, set]
  repeat' (first | exact Effect.same s | exact effectWrite s x value | split | dsimp only)

theorem pageKeeps [MemoryType.Config] (x : BitVec 64) (kind : Memory_Type)
    (level : Paging_Level_Type) (value : BitVec 8) :
    Keeps (Physical_Mem_Write_PTW.Binding.call x kind level value) :=
  writeKeeps x (UInt8.ofNat value.toNat)

theorem msrKeeps (addr : Int) (value : BitVec 64) :
    Keeps (msrCommitBinding.call addr value) := by
  intro s
  unfold msrCommitBinding
  simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, StateT.bind,
    get, getThe, MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift,
    Functor.map, StateT.map, StateT.get, pure, ExceptT.bindCont, set]
  repeat' (first | exact Effect.same s | split | dsimp only)

end JobChannel.HTTPS.Agent.Low.IrqLatch
