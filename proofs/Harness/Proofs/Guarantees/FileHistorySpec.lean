import Harness.Proofs.Guarantees.FileCuts

namespace Harness.Proofs.Headline

open Harness.Spec.Headline JobChannel.HTTPS.Agent JobChannel.Controller

set_option autoImplicit false

def FileEvidenceAtCuts : Prop :=
  ∀ (r : KernelRun) (ed : Edition), PinnedRun r ed → ∀ t, r.Covered t → FileEvidence r t

end Harness.Proofs.Headline
