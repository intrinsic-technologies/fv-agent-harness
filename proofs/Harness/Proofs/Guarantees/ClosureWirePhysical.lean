import Harness.Proofs.Guarantees.ClosureWireTransport
import Harness.Proofs.Headline.ProcessWireJoinPhysical
import Harness.Proofs.ProcessTransportHigh

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace Harness.Proofs.Headline

open JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Kernel.Spec.Guarantees (Booted)
open _root_.Kernel.Proofs.Direct (pin)
open _root_.Kernel.Proofs.Direct.ProcessLaunch (FreshVisits)
open _root_.Kernel.Proofs.Direct.ProcessPipeCall (Receipts Pipes)

theorem physicalServiceForms : ServiceForms := by
  intro r k t p view
  exact serviceFormsOfImplementations highSites p view

end Harness.Proofs.Headline
