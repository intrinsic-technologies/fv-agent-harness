import Kernel.Proofs.MacLogHistory

namespace Kernel.Proofs.Direct.MacLog
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Elf Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k n : Nat} {i : Fin 6}

variable {P I : Invariant}

def Active (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (k : Nat) : Prop :=
  nicActive (traceWith e sig b k) {} ∨
    (CoveredPrefix e sig b (k+1) ∧
      (nicActive (traceWith e sig b k) (obsWith e sig b k) ∨
       nicActive (traceWith e sig b (k+1)) (obsWith e sig b k)))

end Kernel.Proofs.Direct.MacLog
