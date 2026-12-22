import Kernel.Proofs.ChildBirthTransfers
import Kernel.Proofs.ChildCreateApproach
import Kernel.Proofs.ChildCreateReap
import Kernel.Proofs.ChildCreateVector
import Kernel.Proofs.ProcessDescriptorsResumeReap

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
namespace Harness.Proofs.ProcessDisclosure.Capture
open Kernel.Proofs.Direct

variable [Kernel.Proofs.NetworkConfig]

theorem exclusiveAtBoot : ChildCreate.ApproachExclusive := by
  have channels : ChildCreate.ParkChannels := fun out => out.channels
  have cells : ChildCreate.RejectionCells :=
    ⟨fun pick ne => ProcessDescriptors.ResumeCells.rejectedCells pick ne,
      fun fail out ne => ProcessDescriptors.ResumeCells.trapCells fail out ne⟩
  dsimp only [ChildCreate.ApproachExclusive]
  intro w e sig b m x l approach run le cov user silent live row old
  exact ChildCreate.approachExclusive (ChildCreate.retryExclusive channels)
    (ChildCreate.rejectExclusive cells) approach run le cov user silent live row old

theorem firstWorkerAtBoot : ChildCreate.FirstWorker :=
  ChildCreate.firstWorker Kernel.Proofs.Direct.ChildBirth.transferFrame exclusiveAtBoot

end Harness.Proofs.ProcessDisclosure.Capture
