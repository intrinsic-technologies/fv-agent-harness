import Harness.Proofs.ProcessScrubEvidence

set_option autoImplicit false

namespace Harness.Proofs.ProcessScrub

open Harness.Spec.Headline

def PageOnce : Prop :=
  AtVisits fun r k t =>
    ∀ i j, k ≤ i → i < j → j < t → serviceArrival r i ServiceSite.pageConsumed = true →
      serviceArrival r j ServiceSite.pageConsumed = false

end Harness.Proofs.ProcessScrub
