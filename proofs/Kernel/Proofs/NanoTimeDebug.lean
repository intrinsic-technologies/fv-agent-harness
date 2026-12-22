import Kernel.Proofs.SysTransitionDebug
import Kernel.Proofs.NanoTimeRetired
import Kernel.Proofs.RunServiceAcq
import Kernel.Proofs.SlotModelSelected

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (debugOutput)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {model b c d : PlatformState} {u : Fin 16} {ip : Addr}
variable {i j k n h : Nat}

structure AtHandler (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (j k h : Nat) (u : Fin 16) (ip : Addr) (i : Nat)
    (b : PlatformState) : Prop where
  origin : SysTransition.Origin (traceWith e sig model) j u ip (view b)
  selected : SlotModel.Selected w e u b
  data : Resources e sig model k b.cpu.external
  marked : RunService.Marked e sig model h i b
  covered : CoveredPrefix e sig model i
  clock : b.tsc = e.clock.sample i
  earliest : j+1 ≤ i

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
