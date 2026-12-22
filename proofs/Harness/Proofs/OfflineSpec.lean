import Harness.Spec.Headline.Wire
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
namespace Harness.Proofs.Headline

open JobChannel.Controller (Edition)
open JobChannel.HTTPS.Agent Harness.Spec.Headline

def OfflineAtCuts : Prop :=
  ∀ (r : KernelRun) (ed : Edition), PinnedRun r ed → ∀ t, r.Covered t →
    let k := userStart r t
    let n := t - k
    ServiceElf.Main.bootKey r k = none →
      AuthorizedWrites r k n ∧ (tlsOut r k n = [] ∧ wire r t = []) ∧ WireFromTls r t

end Harness.Proofs.Headline
