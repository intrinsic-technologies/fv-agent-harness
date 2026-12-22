import Harness.Proofs.HighMainSpec

set_option autoImplicit false

namespace Harness.Proofs.ServiceObservable.OnlineHistory

open Harness.Spec.Headline
open Kernel.Spec.Guarantees (FirstUser)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf.Transport

def RunsAtCuts : Prop :=
  ∀ {r : KernelRun} {ed : JobChannel.Controller.Edition} {k n : Nat},
    PinnedRun r ed → FirstUser r.state k → r.Covered (k+n) → TlsLibraryContractAt r (k+n) →
      HighMain.Run r k (k+n)

end Harness.Proofs.ServiceObservable.OnlineHistory
