import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.Assembly
import Kernel.Proofs.BootContinuationCpuid
import Kernel.Proofs.ConsoleRunReportPC
import Kernel.Proofs.PrefixPlanBasic

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Report
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 250000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ b c : PlatformState} {i : Nat} {o : StepObs} {up : Bool}

theorem Check.tick (h : Check Kernel.Proofs.selectedDestination w e sig b₀ i b c o) :
    Assembly.Tick w e sig b₀ i b c o :=
  ⟨h.ring,h.control,h.runEdge,h.modelReplay,.inr h⟩

end Kernel.Proofs.Direct.Console.Report
