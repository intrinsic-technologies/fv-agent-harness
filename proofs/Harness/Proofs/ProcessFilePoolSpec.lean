import Harness.Proofs.ProcessToolHandles

namespace Harness.Proofs.ProcessToolFiles

open Kernel.Spec.Guarantees JobChannel.HTTPS.Agent
set_option autoImplicit false

def OpenHistoryAtCuts : Prop :=
  ∀ (r : KernelRun) (k n : Nat), FirstUser r.state k → r.Covered (k+n) →
    OpenHistory r k (k+n)

end Harness.Proofs.ProcessToolFiles
