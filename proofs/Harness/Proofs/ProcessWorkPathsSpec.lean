import Harness.Proofs.ProcessWorkspaceSession
import Kernel.Proofs.ProcessFilesStores

set_option autoImplicit false

namespace Harness.Proofs.ProcessWorkspace
open Harness.Spec.Headline JobChannel.HTTPS.Agent
open Kernel.Spec.Guarantees Kernel.Proofs.Direct.ProcessFiles

def PathsAtCalls : Prop :=
  ∀ {r : KernelRun} {k n : Nat}, r.Covered (k+n) → FirstUser r.state k →
    (∀ m ≤ n, Update (fsRam r k) (fsRam r (k+m))) → Paths r k n

end Harness.Proofs.ProcessWorkspace
