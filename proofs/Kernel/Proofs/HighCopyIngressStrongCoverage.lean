import Kernel.Proofs.AssemblyStrongTick
import Kernel.Proofs.FlowCertAssemblyRestCoverage
import Kernel.Proofs.FlowCertAssemblyReenter
import Kernel.Proofs.NicAdminMacNmi
import Kernel.Proofs.RunNmiPlan
import Kernel.Proofs.RunGuardCost
import Kernel.Proofs.HighCopyIngressAfterPhaseGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open BootPair (VisitAt)
open RunGuardCold (adminPath)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def StrongEdge (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check := fun k x y o =>
  (∃ i, x.cpu.CPL = 3 ∧ UserRun.Checked w e sig b k x i) ∨ StrongTick w e sig b k x y o

variable {poll : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k d : Nat} {i : Fin 16} {o : StepObs}

end Kernel.Proofs.Direct.Assembly.Slice
