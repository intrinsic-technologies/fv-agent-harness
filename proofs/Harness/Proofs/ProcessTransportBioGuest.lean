import Harness.Proofs.ProcessTransportBioProjection
import Harness.Proofs.ProcessTransportCursorLift

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {j : Nat} {s entry : Slot.CPU}

theorem Boundary.projection (b : Boundary r j s) : Bio.Projection (slotCpu r j) s :=
  ⟨b.rip,fun i lt => b.gpr i lt,b.bytes⟩

theorem Boundary.arguments (b : Boundary r j s) (args : bioArguments entry (slotCpu r j)) :
    bioArguments entry s :=
  b.projection.arguments args

end JobChannel.HTTPS.Agent.ServiceElf.Transport
