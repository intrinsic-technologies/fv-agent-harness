import Harness.Proofs.ProcessTransportCursorSplit
import Harness.Proofs.ProcessTransportRecvPublish
import Harness.Proofs.ProcessTransportPollInterface

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Startup JobChannel.CoreTransfer
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.Headline (WireFromTls)
open Kernel.Spec.PacketFilter
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def XportRecvCoverage : Prop :=
  ∀ {r : KernelRun} {k t i : Nat}, Horizon r k t → ViewAt r k t →
    0xddc ≤ i → i < 0xee6 → ExecutesSite r t i

end JobChannel.HTTPS.Agent.ServiceElf.Transport
