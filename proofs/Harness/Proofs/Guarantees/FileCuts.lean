import Harness.Proofs.Guarantees.KernelClauses
import Harness.Proofs.ProcessToolResults
import Harness.Proofs.ProcessPinned

namespace Harness.Proofs.Headline

open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct.ProcessFiles
open Harness.Spec.Headline Harness.Spec.Runtime JobChannel.HTTPS.Agent

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure FileEvidence (r : KernelRun) (t : Nat) : Prop where
  history : ∀ k n, FirstUser r.state k → k+n = t →
    Files.History large r.state k (k+n)
  updates : ∀ k m, FirstUser r.state k → k+m ≤ t →
    Update (fsRam r k) (fsRam r (k+m))

variable {r : KernelRun} {t : Nat}

theorem FileEvidence.confined (files : FileEvidence r t) (cov : r.Covered t) :
    let k := userStart r t
    ChildConfinement r k (t-k) ∧ FilesOutsideWorkUnchanged r k (t-k) :=
  ProcessToolFiles.child_at_cut pinned Kernel.Proofs.Direct.pin_eq_pinned
    cov files.history files.updates

theorem FileEvidence.isolated (files : FileEvidence r t) (cov : r.Covered t) :
    HostSecretIsolated r (userStart r t) (t - userStart r t) :=
  (files.confined cov).1.1

end Harness.Proofs.Headline
