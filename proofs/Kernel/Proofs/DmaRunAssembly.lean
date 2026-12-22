import Kernel.Proofs.Assembly
import Kernel.Proofs.DmaRunDualRing
import Kernel.Proofs.RunNmiAtUser

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k : Nat} {up : Bool} {i : Fin 16}

theorem Dual.assembly (a : Dual up e sig b k x) : Assembly.Device w e sig b k x := by
  cases up
  · exact .offline a
  · exact .online (RunService.Managed.toMarked a)

end Kernel.Proofs.Direct.DmaRun
