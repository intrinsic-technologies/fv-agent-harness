import Kernel.Proofs.ProcessFileRegularLiveExit
import Kernel.Proofs.ProcessFileRegularScheduler
import Kernel.Proofs.ProcessExecCommitRun
import Kernel.Proofs.ProcessExecValidate
import Kernel.Proofs.FileExecResult
import Kernel.Proofs.ProcessPathSemanticsPlan
import Kernel.Proofs.ProcessFilePoolReply
import Kernel.Proofs.ProcessOutExecLoad
import Kernel.Proofs.ProcessOutExecContext
import Kernel.Proofs.ProcessOutExecCleanupPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution
open SlotModel.ProcessRun.Family (AtImageCall execSweepRoom execCallFrame execExitStack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {i : Fin 16} {l : Nat}

theorem Parents.imageCall (old : Parents d.cpu.external)
    (call : AtImageCall w e sig b i d l c) : Parents c.cpu.external := by
  obtain ⟨y,z,t,sw,out,img,mt⟩ := call.route
  have start : Parents y.ram := by
    rw [sw.ram]
    exact framedParents (execCallFrame _ _) old
  have swept : Parents z.ram := start.closeAll out.effect execSweepRoom
  have launch : Parents t.ram := by
    rw [img.ram]
    exact framedParents (execCallFrame _ _) swept
  exact launch.actual mt

theorem Parents.execTransfer : Exec.Transfer Parents := by
  constructor
  · intro m n fr _ old
    exact old.read fr
  · intro w e sig b k i j a n l c _ call _ old
    exact old.imageCall call
  intro w e sig j a l c i _ visit old
  exact old.releaseVisit execExitStack visit

theorem Parents.execUnmodified : AtResult Parents Exec.Unmodified := by
  intro w e sig b j i n ip t c _ _ stop old
  exact old.read stop.1

theorem Parents.execCommit : AtResult Parents Exec.CommitStop := by
  intro w e sig b j i n ip t c _ _ stop old
  obtain ⟨_,_,_,_,_,kept⟩ := stop
  exact old.read kept.1

theorem execParents (run : Continuations Parents) :
    CallRow Parents (fun nr => nr = 23) := by
  have commit : Exec.ToSchedule Parents :=
    Exec.scheduleStages ProcessOutside.Exec.loadMeta ProcessOutside.Exec.contextMeta
      ProcessOutside.Exec.cleanupMeta Parents.execTransfer
  have dead : Exec.AfterExit Parents := by
    intro w e sig b j i r x l ent stop cov next lo hi old
    exact run.exit ent stop.1 stop.2.1 cov next lo hi old
  intro w e sig b j i n ip l ent call nr cov next old
  exact Exec.execRow ProcessPath.plan Exec.validate ProcessFilePool.safeReply
    Parents.execUnmodified Parents.execCommit run.answer (Exec.afterCommit commit run.fresh dead)
    ent call nr cov next old

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
