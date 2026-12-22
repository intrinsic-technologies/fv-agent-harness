import Harness.Spec.Headline.Run
import Harness.Spec.Service.Observable
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
namespace Harness.Proofs.Headline

open Harness.Spec.Headline JobChannel.HTTPS.Agent
open JobChannel.Controller (Edition)

def AuthorizedAtCuts : Prop :=
  ∀ (r : KernelRun) (ed : Edition), PinnedRun r ed → ∀ t, r.Covered t →
    TlsLibraryContractAt r t → AuthorizedWrites r (userStart r t) (t - userStart r t)

end Harness.Proofs.Headline
