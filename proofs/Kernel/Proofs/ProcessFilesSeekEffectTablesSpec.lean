import Kernel.Proofs.ProcessFileRegularState
import Kernel.Proofs.ProcessFilesSeek

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open Kernel.Proofs.Checked.Execution
set_option autoImplicit false

def SeekTables : Prop :=
  ∀ {w e sig b j i ip t c}, SeekAt w e sig b j i ip t c →
    Regular.Tables (traceWith e sig b j).cpu.external → Regular.Tables c.cpu.external

end Kernel.Proofs.Direct.ProcessFiles
