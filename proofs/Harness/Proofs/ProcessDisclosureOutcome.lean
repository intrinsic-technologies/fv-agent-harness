import Harness.Spec.Headline.Conversation
import Harness.Spec.Headline.Provider
import Harness.Proofs.ProcessResultsSpec
import Harness.Spec.Service.Observable
import Harness.Spec.Channel.Harness.Prefixes
import Harness.Spec.Tools.Observable

set_option autoImplicit false

namespace Harness.Proofs.ProcessDisclosure
open Harness.Spec.Headline
open JobChannel.HTTPS.Agent
open JobChannel.Controller (Edition)

def Results : Prop :=
  ∀ (r : KernelRun) (ed : Edition), PinnedRun r ed → ∀ t, r.Covered t →
    ToolResults r (userStart r t) (t - userStart r t)

end Harness.Proofs.ProcessDisclosure
