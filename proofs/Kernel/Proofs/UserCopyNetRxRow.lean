import Kernel.Proofs.UserCopyNetRxMatched
import Kernel.Proofs.UserCopyNetworkPrefix

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Direct.Assembly.Slice (AnswerStop)
set_option autoImplicit false

theorem rxLive :
    CopyGuard.MatchedRow (fun r _ s k => r = 35 ∧ Transport.service KernelLinkMap.pinned s k)
      AnswerStop :=
  rxLiveFrom (fun call svc nr => networkPlan call svc (.inr nr))

end Kernel.Proofs.Direct.CopyGuard
