import Harness.Proofs.ProcessPinned
import Kernel.Proofs.ProcessStores
import Harness.Proofs.Guarantees.KernelClauses

namespace Harness.Proofs.Headline

open Kernel.Spec.Guarantees Kernel.Proofs.Direct
open Harness.Spec.Headline JobChannel.HTTPS.Agent
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

theorem writesConfined {r : KernelRun} {t : Nat} (cov : r.Covered t) :
    WritesConfined r t :=
  ProcessKernel.writes pinned cov

end Harness.Proofs.Headline
