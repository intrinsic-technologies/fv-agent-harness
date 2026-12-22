import Kernel.Proofs.FileExecOutside
import Kernel.Proofs.ProcessExecCommitFresh
import Kernel.Proofs.ProcessExecValidate
import Kernel.Proofs.ProcessFilesOpenEffectParent
import Kernel.Proofs.ProcessOutExecRow
import Kernel.Proofs.ProcessOutOpenRow
import Kernel.Proofs.ProcessOutReleaseRows
import Kernel.Proofs.ProcessOutRemoveRow
import Kernel.Proofs.ProcessOutsideAssemble
import Kernel.Proofs.ProcessOutsideCwdGet
import Kernel.Proofs.ProcessOutsideCwdRow
import Kernel.Proofs.ProcessOutsideDents
import Kernel.Proofs.ProcessOutsideFork
import Kernel.Proofs.ProcessOutsidePipe
import Kernel.Proofs.ProcessOutsideService
import Kernel.Proofs.ProcessOutsideVm

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

theorem outsideOfRegular (regular : ProcessFiles.RegularObjects) :
    ProcessFiles.OutsideUpdates := by
  have wide : WideReply := wideReply ProcessFilePool.wideAnswer
  have front : Exec.Front := ProcessFiles.Exec.outsideFront resolvePrefix
    ProcessFiles.Exec.validate ProcessFilePool.safeReply
  exact @outsideWith _ regular Release.exitRelease
    (openRow enter deny wide resolvePrefix clearPrefix inodePut
      SlotModel.FsRun.SysOpen.Effect.parentPermission)
    (releaseRow route inodePut)
    (dentsRow enter deny wide)
    (removeRow enter wide resolvePrefix)
    (chdirRow enter wide resolvePrefix)
    (getcwdRow enter wide)
    vmRow forkRow
    (Exec.row front ProcessFiles.Exec.fresh Release.execSweep Release.exitRelease inodePut)
    (pipeRow enter wide) serviceRows

end Kernel.Proofs.Direct.ProcessOutside
