import Kernel.Proofs.ProcessFileStatEffect
import Kernel.Proofs.ProcessFileStatPreserved
import Kernel.Proofs.ProcessFileRegularDenial
import Kernel.Proofs.ProcessFileRegularScalar

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine
set_option autoImplicit false
set_option maxRecDepth 8192

namespace Regular

theorem statCallRow {P : Ram → Prop} (frame : ReplyFrame P) (schedule : AfterAnswer P)
    (step : AtResult P StatStop) : CallRow P (fun nr => nr = 8) :=
  statRow (denied frame schedule) (scalar frame schedule) step

theorem statTableRow (schedule : AfterAnswer Tables) : Handler (fun nr => nr = 8) :=
  statCallRow Tables.replyFrame schedule statTables

end Regular

end Kernel.Proofs.Direct.ProcessFiles
