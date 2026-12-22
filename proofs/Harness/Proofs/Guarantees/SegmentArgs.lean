import Harness.Proofs.ProcessTransportBioGuest
import Harness.Proofs.ProcessTransportReadDeltaBio
import Harness.Proofs.ServiceLaunchCopy

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.SegmentTLS
open Kernel.Spec.Machine (stackPtr)
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.ServiceSlot (pcAt)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

theorem bioArgs {r : KernelRun} {j : Nat} {entry u : Slot.CPU}
    (dest : Boundary r j u) (args : bioArguments entry (slotCpu r j))
    (site : u.RIP = pcAt ServiceSite.sendBlock ∨ u.RIP = pcAt ServiceSite.receiveBlock) :
    bioArguments entry u ∧ Launch.Machine.srcEnd + 376 ≤ (stackPtr u).toNat := by
  have projected := dest.arguments args
  exact ⟨projected,(projected site).2.2.2.2.1⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SegmentTLS
