import Kernel.Proofs.ProcessPipeCallJournalBoot
import Kernel.Proofs.ProcessPipeFreshProof
import Kernel.Proofs.AssemblyPipeEffects

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
set_option autoImplicit false
set_option maxRecDepth 8192

theorem physicalFreshScalar : StrongFreshScalar :=
  strongFreshScalar (@SlotModel.SysTransition.PipeEffects.pairedRows _)
    (Receipts.attempts receipts)

end Kernel.Proofs.Direct.ProcessPipeCall
