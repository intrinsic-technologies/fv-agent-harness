import Kernel.Proofs.ConsoleRunReportCheck
import Kernel.Proofs.ConsoleRunCopyPlan
import Kernel.Proofs.LiveEffects

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 250000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {dest : Destination}
  {k : Nat} {b₀ a c : PlatformState} {o : StepObs} {op : Op}

theorem Payload.CopyCheck.tracked (h : Payload.CopyCheck w e sig k a c o) :
    Live.Tracked w e sig k a c o := by
  rcases h with guarded | store
  · exact guarded.1.tracked
  · exact store.tracked

end Kernel.Proofs.Direct.Console
