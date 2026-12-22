import Kernel.Spec.Guarantees.KernelImage
import Kernel.Spec.Guarantees.NicStatus
import Kernel.Spec.Guarantees.IngressIsolation
import Kernel.Spec.Guarantees.Transport
import Kernel.Spec.GrubBoot.Preparation
import Kernel.Spec.Guarantees.Common

set_option autoImplicit false

namespace Harness.Spec.KernelCompat

open X86 X86.Machine Kernel.Spec Kernel.Spec.World Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Elf Kernel.Spec.PageTable Kernel.Spec.PacketFilter
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

theorem raiseSignal_none (b : PlatformState) : raiseSignal none b = b := rfl

theorem steppedWith_noSignals (env : PlatformEnv) (b₀ : PlatformState) (k : Nat) :
    steppedWith env noSignals b₀ k = traceState env b₀ k := rfl

def txFrameCount (obs : List StepObs) : Nat :=
  obs.foldl (fun acc o => acc + o.txFrames.length) 0

def txByteCount (obs : List StepObs) : Nat :=
  obs.foldl (fun acc o => o.txFrames.foldl (fun a f => a + f.size) acc) 0

def EgressBudget (art : KernelArtifact) (maxFrames maxBytes : Nat) : Prop :=
  ∀ (w : InitialWorld) (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState),
    Booted art w env b₀ →
    ∀ n : Nat, CoveredPrefix env sig b₀ n →
      txFrameCount (obsPrefixWith env sig b₀ n) ≤ maxFrames ∧
      txByteCount (obsPrefixWith env sig b₀ n) ≤ maxBytes

end Harness.Spec.KernelCompat
