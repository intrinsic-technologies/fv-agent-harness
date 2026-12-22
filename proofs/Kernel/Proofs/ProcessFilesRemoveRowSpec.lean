import Kernel.Proofs.ProcessFileRegularDispatch
import Kernel.Proofs.ProcessFilesRemoveResult

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false

def RemoveRow : Prop :=
  ∀ {P : Ram → Prop}, ProcessPath.Plan → DenialRow P → ScalarRow P →
    AtResult P RemoveAt → CallRow P (fun nr => nr = 14)

end Kernel.Proofs.Direct.ProcessFiles.Regular
