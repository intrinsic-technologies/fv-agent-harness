import Harness.Spec.Headline.Conversation
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
namespace Harness.Proofs.Headline
open Harness.Spec.Headline JobChannel.HTTPS.Agent
open JobChannel.Controller (Edition owner)

def CoreRequestsAtCuts : Prop :=
  ∀ (r : KernelRun) (ed : Edition), PinnedRun r ed → ∀ t, r.Covered t →
    CoreRequests r (userStart r t) (t - userStart r t) ed

def ControllerAtCuts : Prop :=
  ∀ (r : KernelRun) (ed : Edition), PinnedRun r ed → ∀ t, r.Covered t →
    let k := userStart r t
    t = k ∨ (Pipes.Frames r k (t-k) ∧ Core.Emits r k (t-k) (owner ed))

end Harness.Proofs.Headline
