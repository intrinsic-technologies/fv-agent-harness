import Kernel.Proofs.IngressRunStages

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions RunIngress
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {b c d x y : PlatformState} {e : PlatformEnv} {w : InitialWorld}
variable {sig : SignalSchedule} {k : Nat} {o r : StepObs} {i : Fin 16} {n : Bool}
variable {I : Invariant} {J : Strengthening} {rx : Rx} {t u : BusCpu}

structure PairedTick (I : Invariant) (J : Strengthening) (w : InitialWorld) (e : PlatformEnv)
    (rx : Rx) (sig : SignalSchedule) (b : PlatformState) (k : Nat) (d : PlatformState) : Prop where
  ctx : Context I (Stage J) w e rx sig b (k+1) d (traceWith (withRx e rx) sig b (k+1))
  same : Together d (traceWith (withRx e rx) sig b (k+1))
  backed : PrivateBacked d.cpu.external
  outputs : SameOutputs (obsWith e sig b k) (obsWith (withRx e rx) sig b k)

end Kernel.Proofs.Direct.RunNmi
