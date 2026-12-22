import Harness.Proofs.ProcessTransportBioPushCall
import Harness.Proofs.ProcessTransportBioPoll
import Harness.Proofs.ProcessTransportBioCut
import Harness.Proofs.ProcessTransportCursorLift
import Harness.Proofs.ProcessTransportCursorSplit
import Harness.Proofs.ProcessTransportPollInterface

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

def XportSendSites : Prop :=
  ∀ {r : KernelRun} {k t i : Nat}, Horizon r k t → ViewAt r k t →
    0xc22 ≤ i → i < 0xceb → ExecutesSite r t i

end JobChannel.HTTPS.Agent.ServiceElf.Transport
