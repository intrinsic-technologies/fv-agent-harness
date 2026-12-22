import Harness.Proofs.Guarantees.ScrubBoot
import Harness.Proofs.ProcessScrubClosure
import Harness.Proofs.ProcessScrubWindow

set_option autoImplicit false

namespace Harness.Proofs.ProcessScrub
open JobChannel.HTTPS.Agent.ServiceElf.Transport
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

theorem scrubAtSegmentCuts (views : ServiceTrace.ViewAtTlsCut) (trace : Observed) :
    Headline.ScrubAtCuts :=
  scrubAtObservedCuts (launchesAtTlsCuts views ServiceTrace.tokenReturnAtBoot) trace
    Headline.pinned views Headline.physicalServiceForms

end Harness.Proofs.ProcessScrub
