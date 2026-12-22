import Harness.Proofs.ProcessDisclosureFirstWorker
import Kernel.Proofs.BlockFrameCommons
import Kernel.Proofs.ChildCreatePeerTables

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
namespace Harness.Proofs.ProcessDisclosure.Capture
open Kernel.Proofs.Direct

theorem peersAtBoot [Kernel.Proofs.NetworkConfig] : ChildCreate.PeerTables :=
  ChildCreate.coveredPeerTables Kernel.Proofs.Direct.ChildBirth.transferFrame
    exclusiveAtBoot BlockFrame.toolsFrame

end Harness.Proofs.ProcessDisclosure.Capture
