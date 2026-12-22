import Harness.Proofs.ProcessDisclosureReplies
import Harness.Proofs.ProcessDisclosureTimeline
import Harness.Proofs.Headline.Origin
import Harness.Proofs.Headline.Core

set_option autoImplicit false
namespace Harness.Proofs.ProcessOrdering

open Harness.Spec.Headline
open JobChannel.Controller (Edition)
open JobChannel.HTTPS JobChannel.HTTPS.Agent

def Orders : Prop :=
  ∀ (r : KernelRun) (ed : Edition), PinnedRun r ed → ∀ t, r.Covered t →
    ∀ server : ProviderLog, TlsLibraryContractAt r t → ProviderAuthentic r server →
      let k := userStart r t
      OrderedCommands r k (t - k) ed server (tlsExchanges r k (t - k))

def Silence : Prop :=
  ∀ (r : KernelRun) (ed : Edition), PinnedRun r ed → ∀ t, r.Covered t →
    ∀ server : ProviderLog, TlsLibraryContractAt r t → ProviderAuthentic r server →
      let k := userStart r t
      NoUnansweredCommands r k (t - k) server

end Harness.Proofs.ProcessOrdering
