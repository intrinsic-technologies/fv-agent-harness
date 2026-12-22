import Kernel.Proofs.ProcessFilesBoot
import Kernel.Proofs.ProcessFilesStores
import Kernel.Proofs.ProcessFilesOutside
import Harness.Proofs.ProcessToolProtection

namespace Harness.Proofs.ProcessToolFiles

open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.Execution
open Harness.Spec.Headline Harness.Spec.Runtime JobChannel.HTTPS.Agent
open Kernel.Proofs.Direct.ProcessFiles

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {r : KernelRun} {k n : Nat}

theorem outside_at_cut (pin : Kernel.Proofs.Direct.pin = large)
    (cov : r.Covered (k+n)) (first : FirstUser r.state k)
    (update : Update (fsRam r k) (fsRam r (k+n))) :
    FilesOutsideWorkUnchanged r k n := by
  have hb : Booted Kernel.Proofs.Direct.pin r.world r.env r.initial := by
    rw [pin]
    exact r.boot
  have covered := cov.mono (show k ≤ k+n by omega)
  have init := atFirst (sig := r.signals) hb first
  have key := (userStep (sig := r.signals) hb covered first.1).1
  intro path out u
  exact outside hb.1 key init.empty init.names (update.names init.names) update.fixed
    (fun p hp => (intact hb cov p hp).trans (intact hb covered p hp).symm) path out u

end Harness.Proofs.ProcessToolFiles
