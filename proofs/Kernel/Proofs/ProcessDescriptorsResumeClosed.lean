import Kernel.Proofs.ProcessDescriptorsResume
import Kernel.Proofs.ProcessDescriptorsResumeReap
import Kernel.Proofs.ChildCreateApproach
import Kernel.Proofs.BlockFrameCommons

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessDescriptors
set_option autoImplicit false

theorem descriptorResume : DescriptorResume := by
  have channels : ChildCreate.ParkChannels := fun out => out.channels
  have reject : ChildCreate.RejectionCells :=
    ⟨fun h ne => ResumeCells.rejectedCells h ne,fun h s ne => ResumeCells.trapCells h s ne⟩
  have scheduled : ChildCreate.ApproachFrame := ChildCreate.approachFrame channels reject
  intro world env sigs init issue applied endAt boot covered call nr step next lt
  refine descriptorResumeOf ?_ BlockFrame.toolsFrame boot covered call nr step next lt
  dsimp only [ResumeCells.FirstIndex]
  intro w e sig b m x l approach run le cov user silent live
  exact (scheduled approach 1 run le cov user silent live).index

end Kernel.Proofs.Direct.ProcessDescriptors
