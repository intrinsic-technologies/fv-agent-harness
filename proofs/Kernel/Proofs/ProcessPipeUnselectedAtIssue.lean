import Kernel.Proofs.ProcessPipeUnselectedPlan
import Kernel.Proofs.ProcessPipeUnselectedFresh
import Kernel.Proofs.AssemblyPipeEffects

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
set_option autoImplicit false
set_option maxRecDepth 8192

theorem StrongUnselectedFresh.proved : StrongUnselectedFresh :=
  strongUnselectedFresh scalarPlan (@SlotModel.SysTransition.PipeEffects.pairedRows _)

end Kernel.Proofs.Direct.ProcessPipeCall
