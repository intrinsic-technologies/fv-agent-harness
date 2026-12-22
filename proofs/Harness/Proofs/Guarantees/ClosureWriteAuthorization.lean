import Harness.Proofs.Guarantees.RetainedProof
import Harness.Proofs.Guarantees.Authorize
import Harness.Proofs.Guarantees.AuthorizeSpec
import Harness.Proofs.OfflineSpec

set_option autoImplicit false
namespace Harness.Proofs.Headline
open Harness.Spec.Headline JobChannel.HTTPS.Agent
open JobChannel.Controller (Edition)

def AuthorizedWritesAndOfflineSilenceAtCuts : Prop :=
  ∀ (r : KernelRun) (ed : Edition), PinnedRun r ed → ∀ t, r.Covered t →
    let k := userStart r t
    let n := t - k
    (TlsLibraryContractAt r t → AuthorizedWrites r k n) ∧
    (ServiceElf.Main.bootKey r k = none → tlsOut r k n = [] ∧ wire r t = [])

open ServiceObservable

theorem closeWriteAuthorizationAndOfflineSilence (runs : OnlineHistory.RunsAtCuts) (offline : OfflineAtCuts)
    (online : KeyedPath) : AuthorizedWritesAndOfflineSilenceAtCuts := by
  intro r ed pin t covered
  exact ⟨authorizedAtCuts runs offline ServiceObservable.retained online r ed pin t covered,
    fun absent => (offline r ed pin t covered absent).2.1⟩

end Harness.Proofs.Headline
