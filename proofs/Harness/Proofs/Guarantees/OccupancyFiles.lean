import Harness.Proofs.Guarantees.IngressOccupied
import Kernel.Proofs.ProcessFileRegularLiveOccupied

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.Headline
open JobChannel.HTTPS.Agent
open Harness.Spec.Runtime Harness.Spec.Headline
open Kernel.Spec.Guarantees Kernel.Proofs.Direct
open Harness.Proofs.ProcessWorkspace Harness.Proofs.ProcessToolFiles

theorem occupancyFiles : FileEvidenceAtCuts ∧ OpenHistoryAtCuts ∧ ByteHistoryAtCuts :=
  toolFilesFromOccupancy ProcessFiles.Regular.Holders.occupied

end Harness.Proofs.Headline
