import Harness.Proofs.ProcessToolOrigins

namespace Harness.Proofs.ProcessToolFiles
open Kernel.Spec.Guarantees JobChannel.HTTPS.Agent
set_option autoImplicit false

def ByteHistoryAtCuts : Prop :=
  ∀ (r : KernelRun) (k n : Nat), FirstUser r.state k → r.Covered (k+n) →
    ByteHistory r k (k+n)

end Harness.Proofs.ProcessToolFiles
