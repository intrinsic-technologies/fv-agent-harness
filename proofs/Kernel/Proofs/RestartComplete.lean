import Kernel.Proofs.RestartUser
import Kernel.Proofs.ProcessRingsReleaseTick
import Kernel.Proofs.ProcessRingsLocal
import Kernel.Proofs.ProcessSwitchSurvivorReads

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVisit
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open SlotModel.SysTransition (quiet_of_row)
set_option autoImplicit false
set_option maxRecDepth 8192

theorem releaseCounts : Restart.ReleaseCounts := by
  rintro w e sig g i k x y o step s t rfl rfl p used
  exact (quiet_of_row (s := s) (t := t) (p := p) (step.usedRows p used)).cnt

theorem rejectionReads : Restart.RejectionReads :=
  ⟨fun h ne => ProcessSwitch.rejectedReads h ne,
    fun h s ne => ProcessSwitch.trapSurvivorReads h s ne⟩

theorem restartWithFrames : RestartWithFrames :=
  restartWithFramesOf releaseCounts rejectionReads

theorem restartByUser : RestartByUser :=
  restartByUserOf releaseCounts rejectionReads

end Kernel.Proofs.Direct.ProcessPipeVisit
