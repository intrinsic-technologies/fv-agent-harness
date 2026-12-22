import Harness.Proofs.Direct.Lifecycle
import Harness.Spec.Channel.HTTPS.Reconstruct
import Harness.Proofs.Controller.Owner
import Harness.Spec.Startup
import Harness.Spec.Platform.BusChunks
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
namespace JobChannel.HTTPS.Agent
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Layout
open Harness.Spec.Runtime

theorem descriptor (slot fd : Nat) : Roles.descriptor slot fd = fdAt slot fd := by rfl

end JobChannel.HTTPS.Agent
