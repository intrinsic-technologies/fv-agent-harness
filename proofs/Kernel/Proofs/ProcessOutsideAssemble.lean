import Kernel.Proofs.ProcessFilePoolAnswer
import Kernel.Proofs.ProcessRegularObject
import Kernel.Proofs.ProcessOutChmod
import Kernel.Proofs.ProcessOutExecBridge
import Kernel.Proofs.ProcessOutExecCleanupPlan
import Kernel.Proofs.ProcessOutExecTrace
import Kernel.Proofs.ProcessOutMkdirRow
import Kernel.Proofs.ProcessOutRemoveInode
import Kernel.Proofs.ProcessOutRenameRow
import Kernel.Proofs.ProcessOutScheduleRows
import Kernel.Proofs.ProcessOutVectorBody
import Kernel.Proofs.ProcessOutVectorFinish
import Kernel.Proofs.ProcessOutWritePhysical
import Kernel.Proofs.ProcessOutsideArch
import Kernel.Proofs.ProcessOutsideCases
import Kernel.Proofs.ProcessOutsideClock
import Kernel.Proofs.ProcessOutsideEnter
import Kernel.Proofs.ProcessOutsideFcntl
import Kernel.Proofs.ProcessOutsideKill
import Kernel.Proofs.ProcessOutsidePollRow
import Kernel.Proofs.ProcessOutsideRandom
import Kernel.Proofs.ProcessOutsideRead
import Kernel.Proofs.ProcessOutsideReject
import Kernel.Proofs.ProcessOutsideStat
import Kernel.Proofs.ProcessOutsideTrap
import Kernel.Proofs.ProcessOutsideWait
import Kernel.Proofs.ProcessOutsideWaitRow
import Kernel.Proofs.ProcessOutsideWide

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

theorem outsideWith (regular : ProcessFiles.RegularObjects)
    (exits : Release.ExitRelease)
    (openFile : Row (fun r => r = 4)) (close : Row (fun r => r = 5 ∨ r = 28))
    (dents : Row (fun r => r = 11)) (remove : Row (fun r => r = 13 ∨ r = 14))
    (chdir : Row (fun r => r = 16)) (getcwd : Row (fun r => r = 17))
    (vm : Row (fun r => 18 ≤ r ∧ r ≤ 20)) (fork : Row (fun r => r = 22))
    (exec : Row (fun r => r = 23 ∨ r = 25)) (pipe : Row (fun r => r = 27))
    (network : ServiceRows) : ProcessFiles.OutsideUpdates := by
  have wide : WideReply := wideReply ProcessFilePool.wideAnswer
  have reply : WriteReply := writeReply wide
  have targets : WriteTargetsAtEntry := fun ent _ k _ => regular.entry ent k
  have parked : ParkTargets := fun handler _ k _ => regular.park handler k
  have vectors : VectorPlan := vectorPlan writePlan
  have teardown : ProcRelease := Exec.ofExitRelease exits inodePut
  have cleanup : Exec.Cleanup := Exec.cleanupOf Exec.cleanupBefore
  have sched : Scheduler := @scheduleWith _ writePlan vectors parked
    ScheduleProof.Wait.waitFrames ScheduleProof.Poll.pollFrames
    (ScheduleProof.rejectCuts teardown cleanup)
  exact @ofCases _
    (readRow enter wide ScheduleProof.Read.scalarPlan) (scalarWrite enter reply targets)
    (readvRow enter wide ScheduleProof.Read.vectorPlan) (vectorRow enter reply targets vectors)
    openFile close (statRow enter wide resolvePrefix) (chmodRow enter deny wide resolvePrefix)
    dents (mkdirRow enter deny wide resolvePrefix) remove (renameRow enter deny wide inodePut)
    chdir getcwd vm archRow fork exec (waitRow enter) (killRow teardown) pipe
    (fcntlRow route) (pollRow enter wide) (clockRow route wide) (randomRow route wide)
    network (trapRow teardown cleanup) sched

end Kernel.Proofs.Direct.ProcessOutside
