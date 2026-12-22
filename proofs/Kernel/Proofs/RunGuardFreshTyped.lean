import Kernel.Proofs.RunGuardFreshBlocked

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Direct
open Direct.LoaderBoundary (AvoidCert)
open Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {B : Check} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {s : TraceStates} {j n : Nat} {i : Fin 16} {ip : Addr} {x : View}

def TickOf (B : Check) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check :=
  fun t x y o => SysTransition.PidStep w e sig t x y o ∨
    Registry.PC.Avoid.Step HistKept w e sig t x y o ∨ (B t x y o ∧ StrongParkTick w e sig b t x y o)

theorem TickOf.tick {t : Nat} {x y : PlatformState} {o : StepObs} (h : TickOf B w e sig b t x y o) :
    RunGuardCold.Fresh.Tick w e sig b t x y o := by
  rcases h with p | av | ⟨_,s⟩
  · exact .inl p
  · exact .inr (.inl av)
  · exact .inr (.inr s)

variable {c : PlatformState} {l : Nat}

end Kernel.Proofs.Direct.RunGuardCold.Fresh
