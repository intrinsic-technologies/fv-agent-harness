import Harness.Proofs.SpecSupport.Channel.Broker.Program
import Harness.Spec.Channel.Harness.Execution
import Harness.Spec.Channel.Padded.Advantage

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker

def reject : Word32 := BitVec.ofInt 32 (-1)

end JobChannel.Broker
