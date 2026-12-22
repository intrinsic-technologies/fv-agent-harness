import Harness.Proofs.ProcessTransportCursorSplit
import Harness.Proofs.ProcessTransportRecvPhysical

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.Headline (WireFromTls bioArguments)
open Kernel.Spec.PacketFilter
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def ReceiveBlockSites : Prop :=
  ∀ {r : KernelRun} {k t i : Nat}, Horizon r k t → ViewAt r k t →
    0x1685 ≤ i → i < 0x16fd → ExecutesSite r t i

end JobChannel.HTTPS.Agent.ServiceElf.Transport
