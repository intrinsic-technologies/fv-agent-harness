import Kernel.Proofs.ProcessFilePoolLow
import Kernel.Proofs.ProcessFilePoolFork
import Kernel.Proofs.ProcessFilePoolExecRow
import Kernel.Proofs.ProcessFilePoolWaiting
import Kernel.Proofs.ProcessFilePoolExit
import Kernel.Proofs.ProcessFilePoolKill
import Kernel.Proofs.ProcessFilePoolPipe
import Kernel.Proofs.ProcessFilePoolFcntl
import Kernel.Proofs.ProcessFilePoolFault
import Kernel.Proofs.FileExecOutside
import Kernel.Proofs.ProcessExecCommitFresh
import Kernel.Proofs.ProcessExecValidate
import Kernel.Proofs.ProcessOutReleaseLiveSweep
import Kernel.Proofs.ProcessOutRenameResolvePlan
import Kernel.Proofs.ProcessOutExecBridge
import Kernel.Proofs.ProcessOutExecLoad
import Kernel.Proofs.ProcessOutExecContext

namespace Kernel.Proofs.Direct.ProcessFilePool
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

open ProcessOutside.Release.Live (Put ofIntact execSweep exitRelease)
open ProcessOutside.Exec (loadMeta contextMeta cleanupMeta cleanupOf cleanupBefore)

private theorem processCases (n : Nat) (h : 22 ≤ n ∧ n ≤ 29) :
    n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 := by omega

variable [Kernel.Proofs.NetworkConfig]

theorem processRows (occ : OccupiedAtUser) : Row (fun n => 22 ≤ n ∧ n ≤ 29) := by
  unfold Row
  dsimp only
  intro w e sig b j i n ip t ent call nr cov part keep fd o inode held
  have schedule : AnswerSchedule := afterAnswer occ
  have put : Put := ofIntact ProcessOutside.inodePutIntact ⟨b.cpu.oracle,0⟩
  rcases processCases _ nr with h | h | h | h | h | h | h | h
  · exact forkRow schedule ent call h cov part keep held
  · have front : ProcessFiles.Exec.PoolPlan := ProcessFiles.Exec.poolPlan
      (ProcessFiles.Exec.outsideResolver ProcessOutside.resolvePrefix)
      ProcessFiles.Exec.validate safeReply
    exact Image.execRow occ allRetries front execSweep exitRelease put loadMeta contextMeta
      ProcessFiles.Exec.fresh cleanupMeta ent call h cov part keep held
  · exact waitRow occ allRetries ent call h cov part keep held
  · exact exitRow occ allRetries exitRelease put (cleanupOf cleanupBefore) ent call h cov part keep held
  · exact killRow occ schedule exitRelease put ent call h cov part keep held
  · exact pipeRow schedule ent call h cov part keep held
  · exact releases occ ent call (Or.inr h) cov part keep held
  exact fcntlRow schedule ent call h cov part keep held

theorem allFaults (occ : OccupiedAtUser) : FaultRow := by
  intro w e sig b j i t ent land cov part fd o inode held
  have put : Put := ofIntact ProcessOutside.inodePutIntact ⟨b.cpu.oracle,0⟩
  exact faultRow occ allRetries exitRelease put (cleanupOf cleanupBefore) ent land cov part held

end Kernel.Proofs.Direct.ProcessFilePool
