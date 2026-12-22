import Kernel.Proofs.BootContinuationGuarded
import Kernel.Proofs.ConsoleRunEdge

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b c model : PlatformState} {o : StepObs} {dest : Destination} {pc ret : Addr}
  {mask : UInt8} {post : Resume.Post}

theorem ReportStep.modelReplay (h : ReportStep dest w e sig model i b c o) :
    BootPair.ModelReplay w e sig i b := by
  rcases h with guarded | access
  · exact guarded.modelReplay
  · exact access.modelReplay

end Kernel.Proofs.Direct.Console
