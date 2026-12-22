import Harness.Spec.Headline.Run
import Harness.Spec.Service.Observable

variable [deployment : Harness.Spec.Deployment]
set_option autoImplicit false
namespace Harness.Spec.Headline

open JobChannel.HTTPS JobChannel.HTTPS.Agent

/-- We trust TLS to authenticate the provider and bind each delivered HTTP reply
to the request it answered. The provider need not obey the prompt or choose safe commands. -/
def ProviderAuthentic (r : KernelRun) (server : ProviderLog) : Prop :=
  ∀ t, r.Covered t →
    let k := userStart r t
    ∀ i body raw, (tlsExchanges r k (t - k))[i]? = some (body, raw) →
      server responses (label r k) i body raw

end Harness.Spec.Headline
