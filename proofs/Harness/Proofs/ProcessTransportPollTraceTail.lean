import Harness.Proofs.ProcessTransportPollTraceTailBody
import Harness.Proofs.ProcessTransportTraceSender
import Harness.Proofs.ProcessServiceCallsAdvance
import Harness.Proofs.ProcessScrubQuiet

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open _root_.Harness.Proofs.ProcessScrub (certQuiet)

theorem traceTailCallAbove : TraceTailCallAbove :=
  traceTailCallAboveOf (tracePushActive ServiceTrace.advanceThrough certQuiet)
    (tracePushSkipped ServiceTrace.advanceThrough certQuiet)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
