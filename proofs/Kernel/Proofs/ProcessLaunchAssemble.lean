import Kernel.Proofs.ProcessLaunchBoot
import Kernel.Proofs.ProcessLaunchVisit
import Kernel.Proofs.ProcessLaunchUnused

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessLaunch
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192

theorem launch (visits : FreshVisits) {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {k n : Nat} (boot : Booted pin w e b) (first : FirstUser (traceWith e sig b) k)
    (cov : CoveredPrefix e sig b (k+n)) : ProcessView.Launch w (traceWith e sig b) k (k+n) :=
  ⟨firstUser boot first,topology boot first,unused boot first,firstWindows boot first,
    firstLoaded boot first,initial visits boot first cov⟩

end Kernel.Proofs.Direct.ProcessLaunch
