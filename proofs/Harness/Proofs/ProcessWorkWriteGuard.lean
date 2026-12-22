import Harness.Proofs.ProcessToolsFirstPath
import Harness.Proofs.ProcessResultsRoute

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessWorkWrite
open ToolsShared

abbrev CleanPath := ProcessTools.Path ProcessTools.OffGate

theorem route {s t : CPU} (h : CleanPath s t) : ProcessResults.Route s t := by
  induction h with
  | nil => exact .nil _
  | cons _ step _ ih => exact .cons step ih

end JobChannel.HTTPS.Agent.ProcessWorkWrite
