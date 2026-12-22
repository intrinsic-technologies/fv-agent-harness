import Harness.Proofs.ProcessOrderingSpec
import Harness.Proofs.ServiceObservable
import Harness.Proofs.ProcessDisclosureAuth
import Harness.Proofs.ProcessDisclosureReplies
import Harness.Proofs.ProcessDisclosureTimeline
import Harness.Spec.Headline.Conversation
import Harness.Spec.Headline.Provider
import Harness.Proofs.ProcessResultsSpec
import Harness.Proofs.ServiceObservableStream
import Harness.Proofs.Headline.Origin
import Harness.Proofs.Headline.Core
import Harness.Proofs.ProcessCut
import Harness.Spec.Service.Observable
import Harness.Proofs.ProcessDisclosureOutcome
import Harness.Proofs.Guarantees.AuthorizeSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

namespace Harness.Proofs.ProcessOrdering

theorem silence (ordered : Orders) : Silence := by
  intro r ed pin t covered server tls auth
  exact Headline.noUnansweredCommands (ordered r ed pin t covered server tls auth)
    (auth t covered)

end Harness.Proofs.ProcessOrdering
