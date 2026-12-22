import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.RunEdgePolicy

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunRules
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {I G : Invariant} {w v : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b c x y : PlatformState} {k : Nat} {J : RunIngress.Strengthening}

theorem targets (rules : RunRules I) (net : Kernel.Proofs.Checked.selectedNetworkTransportIsolation)
    (ring : RunSecurity.RingRule (RunPrefix I) userMappingsConfined awsInterruptProfile)
    (progress : Kernel.Proofs.Checked.FiniteNmiProgress pin)
    (paired : RunIngress.Local (RunPrefix I) J) (mac : Kernel.Proofs.Checked.selectedMacAdoption)
    (console : Console.Rule pin Kernel.Proofs.selectedDestination G)
    (key : Kernel.Proofs.Checked.selectedStartupPageConfinement) (prep : Kernel.Proofs.Checked.GrubBoot.Preparation pin) :
    Kernel.Proofs.Checked.Results := by
  exact GuaranteeReduction.guarantees rules.run net rules.io ring progress rules.returns
    paired mac console key prep

end Kernel.Proofs.Direct.RunRules
