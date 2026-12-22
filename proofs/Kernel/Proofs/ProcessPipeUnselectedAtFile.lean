import Kernel.Proofs.ProcessPipeUnselectedRegularProof
import Kernel.Proofs.ProcessPipeUnselectedStep
import Kernel.Proofs.AssemblyPipeEffects

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
set_option autoImplicit false
set_option maxRecDepth 8192

theorem regularFreshWriteOne : RegularFreshWrite 1 := by
  apply regularFreshWrite (@SlotModel.SysTransition.PipeEffects.pairedRows _)
  intro w e sig i s t obs p hw h
  exact scalarSameCount (s := s) (t := t) (p := p) (i := i) hw h

end Kernel.Proofs.Direct.ProcessPipeCall
