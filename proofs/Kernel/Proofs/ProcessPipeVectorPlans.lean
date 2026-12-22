import Kernel.Proofs.ProcessPipeVectorLoop
import Kernel.Proofs.ProcessPipeVectorRead
import Kernel.Proofs.ProcessPipeVectorWrite

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVector
open SlotModel.VectorIO.Attributed
set_option autoImplicit false
set_option maxRecDepth 8192

theorem vectorPlans : VectorPlans := by
  refine ⟨readPlan scalarRead,writePlan ?_,origin⟩
  intro w e sig C i sp ret a x j he ci src ready seg kc ch fd
  exact scalarWrite he ci src ready seg kc ch fd

end Kernel.Proofs.Direct.ProcessPipeVector
