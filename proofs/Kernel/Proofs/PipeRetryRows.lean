import Kernel.Proofs.PipeRetryAttempt
import Kernel.Proofs.ProcessRingsParkStep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
set_option autoImplicit false
set_option maxRecDepth 8192

theorem retention : ParkRetention := by
  intro w e sig k a c o base J step hw avoid skip mx dma nic
  exact SlotModel.SysTransition.NonRow.parkStep step hw avoid skip mx dma nic

theorem liftScalar : LiftPlan := liftPlan retention

end Kernel.Proofs.Direct.PipeRetry
