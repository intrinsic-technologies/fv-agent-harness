import Kernel.Spec.Statement

namespace Kernel.Proofs.Premise
open X86 X86.Machine Kernel.Spec.Platform Kernel.Spec.Statement Kernel.Spec.Layout

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private def leaf (n : Nat) : Cpuid.Registers :=
  if n = 0 then (1, 0, 0, 0)
  else if n = 1 then (0, 0, 0, 0x07011050)
  else if n = 0x80000000 then (0x80000008, 0, 0, 0)
  else if n = 0x80000001 then (0, 0, 0, 0x00100000)
  else if n = 0x80000008 then (0x302e, 0, 0, 0)
  else (0, 0, 0, 0)

@[instance_reducible]
private def processor : Processor :=
  (Processor.initialize (fun _ _ n _ => .ok (leaf n))
    (default : X86.State Ram) .Core 64).toOption.get (by rfl)

@[instance_reducible]
private def numeric {σ : Type} : Bindings.Numerical σ where
  reciprocal := ⟨fun _ => pure 0⟩
  reciprocalSqrt := ⟨fun _ => pure 0⟩
  exp2m1 := ⟨fun _ => pure default⟩
  sin := ⟨fun _ => pure default⟩
  cos := ⟨fun _ => pure default⟩
  sincos := ⟨fun _ => pure default⟩
  tan := ⟨fun _ => pure default⟩
  atan2 := ⟨fun _ _ => pure default⟩
  mulLog2 := ⟨fun _ _ => pure default⟩
  mulLog2p1 := ⟨fun _ _ => pure default⟩

private theorem numeric_total (σ : Type) : NumericalPureTotalFor σ numeric := by
  unfold NumericalPureTotalFor
  repeat' apply And.intro
  all_goals intros; exact ⟨_, fun _ => rfl⟩

private def bindings : StaticPlatformBindings where
  processor := processor
  memoryType := MemoryType.Config.default
  cacheControl := Bindings.CacheControl.unavailable
  numerical := numeric
  remainderReduction := .fixed 0
  fxsave := canonicalFxsaveBindings
  compareMemory := .fixed false false false
  stackReturn := .fixed false false
  daz16 := ⟨fun x => pure x.DAZ⟩
  ftz16 := ⟨fun x => pure x.FTZ⟩

def env : PlatformEnv where
  staticBindings := bindings
  isaOracle := {}
  rxFrames := fun _ => none
  bootSeed := ⟨Array.replicate 32 0⟩
  bootEpochSec := 0

private theorem layout : StaticPlatformBindings.ValidForLayout c6iMetalLayout bindings := by
  refine ⟨rfl, by decide, by decide, ?_, ?_, rfl, rfl, fun {_} => rfl,
    fun {_} => rfl, fun {_} => rfl, fun {_} => rfl, numeric_total Ram,
    fun {_} _ _ => rfl, fun {_} _ _ => rfl, by decide, by decide, by decide⟩
  · exact fun a _ _ => ⟨leaf a.toNat, rfl⟩
  · exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem capabilities : CpuCapabilities bindings :=
  ⟨false, fun _ _ => ⟨leaf 0x80000000, leaf 0x80000008, leaf 0x80000001, leaf 1,
    rfl, rfl, rfl, by decide, rfl, rfl, rfl, rfl⟩⟩

theorem valid_env : EnvValid c6iMetalLayout env :=
  ⟨layout, capabilities, numeric_total Kernel.Spec.Uart.Bus, rfl⟩

end Kernel.Proofs.Premise
