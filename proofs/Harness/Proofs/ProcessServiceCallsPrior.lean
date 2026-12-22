import Harness.Proofs.ProcessServiceCallsAssemblySpec
import Harness.Proofs.ProcessCut

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
open Kernel.Spec.Guarantees
open _root_.Harness.Spec.Headline
open _root_.Harness.Proofs.ProcessScrub (Step)
open JobChannel.Controller (Edition)

def ViewFromPrior : Prop :=
  ∀ {r : KernelRun} {ed : Edition} {k t : Nat}, PinnedRun r ed → r.Covered t →
    FirstUser r.state k → k ≤ t →
    (∀ j, k ≤ j → j < t → During (Step r k j) k j) → ViewAt r k t

theorem viewAfterObserved (views : ViewFromPrior)
    (obs : _root_.Harness.Proofs.ProcessScrub.Observed) : ViewAtTlsCut := by
  intro r ed t pin cov first tls
  exact views pin cov first (_root_.Harness.Proofs.ProcessCut.start r t).1
    (fun j lo hi => (obs r ed pin _ j first lo (cov.mono (Nat.le_of_lt hi)) (tls.mono (Nat.le_of_lt hi))).1)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
