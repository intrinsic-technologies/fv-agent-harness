import Kernel.Proofs.ChildBirthApplied
import Kernel.Proofs.ChildCreateSpec
import Kernel.Proofs.ChildRow
import Kernel.Proofs.ChildCreateDup
import Kernel.Proofs.ChildCreatePreserve
import Kernel.Proofs.FsRecoverySysCloseRetains
import Kernel.Proofs.ProcessFilesReply
import Kernel.Proofs.FsSyscallOpenChannels
import Kernel.Proofs.FsSyscallPipe2Made
import Kernel.Proofs.ChildBirthDup
import Kernel.Proofs.ProcessSwitchOpen
import Kernel.Proofs.FsRunFileFields
import Kernel.Proofs.ChildCreateApproachSpec
import Kernel.Proofs.FileExecResult
import Kernel.Proofs.ProcessExecCommitRows
import Kernel.Proofs.FsSyscallReleaseSpan
import Kernel.Proofs.ProcessSwitchFault
import Kernel.Proofs.ColdGuardSlotFcntlAlias
import Kernel.Proofs.ProcessSwitchReplies
import Kernel.Proofs.VisitFcntlKeep
import Kernel.Proofs.ChildBirthPeer
import Kernel.Proofs.ChildBirthFirst
import Kernel.Proofs.ProcessDescriptorsResumeApplied
import Kernel.Proofs.ProcessSwitchImagePathOpen
import Kernel.Proofs.BlockFrameCommons
import Kernel.Proofs.ChildCreateApproach
import Kernel.Proofs.ProcessDescriptorsResumeReap
import Kernel.Proofs.ProcessExecCommitRun
import Kernel.Proofs.ProcessExecValidate
import Kernel.Proofs.ProcessFilePoolReply
import Kernel.Proofs.ProcessOutExecCleanupPlan
import Kernel.Proofs.ProcessOutExecContext
import Kernel.Proofs.ProcessOutExecLoad
import Kernel.Proofs.ProcessPathSemanticsPlan

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
namespace Kernel.Proofs.Direct.ChildBirth

theorem transferFrame : ChildCreate.ApproachFrame := by
  have channels : ChildCreate.ParkChannels := fun out => out.channels
  have cells : ChildCreate.RejectionCells :=
    ⟨fun pick ne => ProcessDescriptors.ResumeCells.rejectedCells pick ne,
      fun fail out ne => ProcessDescriptors.ResumeCells.trapCells fail out ne⟩
  dsimp only [ChildCreate.ApproachFrame]
  intro w e sig b m x l step p run le cov user gap live
  exact ChildCreate.approachFrame channels cells step p run le cov user gap live

end Kernel.Proofs.Direct.ChildBirth
