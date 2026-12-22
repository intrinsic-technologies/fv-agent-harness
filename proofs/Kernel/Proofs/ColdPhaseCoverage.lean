import Kernel.Proofs.ColdPhase
import Kernel.Proofs.ServiceBootInputs

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ColdPhase
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false

theorem At.bootCoverage {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a : PlatformState} {i : Nat} (h : At w e sig b i a) (hb : Booted pin w e b) :
    RunIngress.BootCoverage e sig b i := by
  apply RunIngress.BootCoverage.of_span (y := a)
  apply RunIngress.BootCheck.cold h.path (Boundary.boot hb).cold
  intro n x y obs chk
  rw [chk.cold.quiet]

end Kernel.Proofs.Direct.ColdPhase
