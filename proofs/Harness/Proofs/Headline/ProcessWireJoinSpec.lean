import Harness.Spec.Headline.Wire
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
namespace Harness.Proofs.Headline

open Harness.Spec.Headline JobChannel.HTTPS.Agent
open JobChannel.Controller (Edition)

def WireAtCuts : Prop :=
  ∀ (r : KernelRun) (ed : Edition), PinnedRun r ed → ∀ t, r.Covered t →
    TlsLibraryContractAt r t → WireFromTls r t

end Harness.Proofs.Headline
