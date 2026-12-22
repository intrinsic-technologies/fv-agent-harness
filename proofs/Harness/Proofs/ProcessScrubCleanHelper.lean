import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.ProcessScrubHelper
import Harness.Proofs.ProcessTransportActiveSetup

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessScrub
open Harness.Spec.Headline Harness.Spec.ServiceSlot
open Harness.Spec.ServiceSecurity (slotCpu)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] Harness.Spec.Runtime.Run.state

def CleanHelperStep (r : KernelRun) (k t j : Nat) : Prop :=
  HelperStep r k t j ∧ (serviceUser r j = true → (slotCpu r j).RIP ≠ pcAt 0x90)

end Harness.Proofs.ProcessScrub
