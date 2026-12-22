import Harness.Spec.Headline.Run
import Harness.Proofs.ProcessCoreEmissions

namespace Harness.Proofs.Headline

open Harness.Spec.Headline JobChannel.HTTPS.Agent Kernel.Spec.Guarantees
open JobChannel.Controller (Edition)

set_option autoImplicit false

def PinnedSchedule : Prop :=
  ∀ (r : KernelRun) (ed : Edition), PinnedRun r ed → ∀ k n,
    FirstUser r.state k → r.Covered (k+n) → ProcessCore.Scheduled r k n

end Harness.Proofs.Headline
