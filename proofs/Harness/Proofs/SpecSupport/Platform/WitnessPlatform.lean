import Kernel.Spec.Statement

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.Witness

open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Statement

private def answer (leaf : Nat) : Cpuid.Registers :=
  if leaf == 0 then (0x14, 0x756e6547, 0x6c65746e, 0x49656e69)
  else if leaf == 1 then (0x00000663, 0x00000800, 0x80002001, 0x078bfbfd)
  else if leaf == 2 then (1, 0, 0, 0)
  else if leaf == 0x80000000 then (0x80000008, 0, 0, 0)
  else if leaf == 0x80000001 then (0x00000663, 0, 0x00000001, 0x20100800)
  else if leaf == 0x80000008 then (0x3034, 0, 0, 0)
  else (0, 0, 0, 0)

@[instance_reducible] private def cpu : Processor :=
  let query : Cpuid.Query := fun _ _ leaf _ => .ok (answer leaf)
  (Processor.initialize query (default : X86.State Unit) .Core).toOption.get (by rfl)

@[instance_reducible] private def numerical {σ : Type} : Bindings.Numerical σ where
  reciprocal     := ⟨fun _ => pure 0#32⟩
  reciprocalSqrt := ⟨fun _ => pure 0#32⟩
  exp2m1         := ⟨fun _ => pure (0#80, false, 0#6)⟩
  sin            := ⟨fun _ => pure (0#80, false, false, 0#6)⟩
  cos            := ⟨fun _ => pure (0#80, false, false, 0#6)⟩
  sincos         := ⟨fun _ => pure (0#80, 0#80, false, false, 0#6)⟩
  tan            := ⟨fun _ => pure (0#80, 0#80, false, false, 0#6)⟩
  atan2          := ⟨fun _ _ => pure (0#80, false, 0#6)⟩
  mulLog2        := ⟨fun _ _ => pure (0#80, false, 0#6)⟩
  mulLog2p1      := ⟨fun _ _ => pure (0#80, false, 0#6)⟩

private theorem numerical_total (σ : Type) : NumericalPureTotalFor σ numerical := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals intros; exact ⟨_,fun _ => rfl⟩

private def hardware : StaticPlatformBindings where
  processor := cpu
  memoryType := MemoryType.Config.default
  cacheControl := Bindings.CacheControl.unavailable
  numerical := numerical
  remainderReduction := .fixed 0
  fxsave := canonicalFxsaveBindings
  compareMemory := .fixed false false false
  stackReturn := .fixed false false
  daz16 := ⟨fun x => pure x.DAZ⟩
  ftz16 := ⟨fun x => pure x.FTZ⟩

private theorem layout : hardware.ValidForLayout c6iMetalLayout := by
  refine ⟨rfl,?_,?_,fun leaf _ _ => ⟨answer leaf.toNat,rfl⟩,
    ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,
     fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩,
    rfl,rfl,fun {_} => rfl,fun {_} => rfl,fun {_} => rfl,fun {_} => rfl,
    numerical_total Ram,fun _ _ => rfl,fun _ _ => rfl,?_,?_,?_⟩
  all_goals decide

private theorem capabilities : CpuCapabilities hardware :=
  ⟨true,fun _ _ => ⟨answer 0x80000000,answer 0x80000008,answer 0x80000001,answer 1,
    rfl,rfl,rfl,Nat.le_refl _,rfl,rfl,rfl,rfl⟩⟩

def platform : PlatformEnv where
  staticBindings := hardware
  isaOracle := {}
  rxFrames := fun _ => none
  bootSeed := ⟨Array.replicate 32 0x5a⟩
  bootEpochSec := 1765000000

theorem platform_valid : EnvValid c6iMetalLayout platform :=
  ⟨layout,capabilities,numerical_total Uart.Bus,rfl⟩

end JobChannel.HTTPS.Agent.Witness
