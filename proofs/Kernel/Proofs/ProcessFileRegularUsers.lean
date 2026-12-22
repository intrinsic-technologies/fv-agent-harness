import Kernel.Proofs.ProcessFileRegularBoot
import Kernel.Proofs.ProcessFileRegularRows
import Kernel.Proofs.ProcessFileRegularQueries
import Kernel.Proofs.ProcessFileRegularQuiet
import Kernel.Proofs.ProcessFileRegularDirectory
import Kernel.Proofs.ProcessFileRegularFork
import Kernel.Proofs.ProcessFileRegularPipe
import Kernel.Proofs.ProcessFileRegularFcntlTables
import Kernel.Proofs.ProcessFileBlocksDevices
import Kernel.Proofs.ProcessFileBlocksGetcwd
import Kernel.Proofs.ProcessFileBlocksFstat
import Kernel.Proofs.ProcessFileBlocksFault
import Kernel.Proofs.ProcessFileBlocksExit
import Kernel.Proofs.ProcessFileBlocksVm
import Kernel.Proofs.ProcessFileBlocksKill
import Kernel.Proofs.ProcessFileBlocksNetwork
import Kernel.Proofs.ProcessFileBlocksPoll
import Kernel.Proofs.ProcessFilesDomainWait
import Kernel.Proofs.ProcessExecCommitRun
import Kernel.Proofs.ProcessExecValidate
import Kernel.Proofs.FileExecResult
import Kernel.Proofs.ProcessFilePoolReply
import Kernel.Proofs.ProcessOutScheduleProof
import Kernel.Proofs.ProcessOutsideWait
import Kernel.Proofs.ProcessOutsidePoll
import Kernel.Proofs.ProcessOutsideRescan
import Kernel.Proofs.ProcessOutExecLoad
import Kernel.Proofs.ProcessOutExecContext
import Kernel.Proofs.ProcessOutExecCleanupPlan
import Kernel.Proofs.ProcessOutExecReleaseAlong
import Kernel.Proofs.ProcessOutReleaseLiveFollow
import Kernel.Proofs.ProcessOutReleaseLiveSweep
import Kernel.Proofs.ProcessOutRemoveZero

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution
open ProcessOutside.ScheduleProof
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

private theorem execLive (run : Continuations LiveTables) :
    CallRow LiveTables (fun nr => nr = 23) := by
  have commit : Exec.ToSchedule LiveTables :=
    Exec.scheduleStages ProcessOutside.Exec.loadMeta ProcessOutside.Exec.contextMeta
      ProcessOutside.Exec.cleanupMeta LiveTables.execTransfer
  have dead : Exec.AfterExit LiveTables := by
    intro w e sig b j i r x l ent stop cov next lo hi old
    exact run.exit ent stop.1 stop.2.1 cov next lo hi old
  intro w e sig b j i n ip l ent call nr cov next old
  exact Exec.execRow ProcessPath.plan Exec.validate ProcessFilePool.safeReply
    LiveTables.execUnmodified LiveTables.execCommit run.answer
    (Exec.afterCommit commit run.fresh dead) ent call nr cov next old

private theorem tableCalls (occ : AtUser Occupied) (run : Continuations LiveTables) :
    Handler (fun _ => True) := by
  have answer : AfterAnswer Tables := answerOfLive occ run.answer
  have park : AfterPark Tables := parkOfLive occ run.park
  have read : ∀ {m n}, Frame SlotModel.SysSeek.ReadByte m n → Tables m → Tables n :=
    fun fr old => old.frame fr
  have live : ∀ {m n}, Frame SlotModel.SysSeek.ReadByte m n → LiveTables m → LiveTables n :=
    fun fr old => old.frame fr
  have save : ScalarRow Tables := scalar Tables.replyFrame answer
  have wait4 : CallRow Tables (fun nr => nr = 24) :=
    waitRow read Tables.replyFrame Tables.wakeFrame answer park
  have polling : CallRow Tables (fun nr => nr = 30) :=
    pollRow read Tables.replyFrame Tables.wakeFrame answer park
  have leave : CallRow LiveTables (fun nr => nr = 25) :=
    exitRow live (fun old ha done => old.exit ha done) run.exit
  have kill : CallRow LiveTables (fun nr => nr = 26) :=
    killRow live (fun old ha done => old.exit ha done) run.answer
  intro w e sig b j i n ip l ent call _ cov next old
  let nr := (regRax (Checked.Execution.traceWith e sig b j).cpu).toNat
  by_cases high : 37 ≤ nr
  · exact unknownSaved Tables.replyFrame answer ent call high cov next old
  have cases37 : ∀ r : Fin 37, r.val ∈ [0,1,2,3,4,5,6,8,10,11,12,14,15,28] ∨
      r.val = 7 ∨ r.val = 9 ∨ r.val = 13 ∨ r.val = 16 ∨ r.val = 17 ∨
      (r.val = 18 ∨ r.val = 19 ∨ r.val = 20) ∨ r.val = 21 ∨ r.val = 22 ∨ r.val = 23 ∨
      r.val = 24 ∨ r.val = 25 ∨ r.val = 26 ∨ r.val = 27 ∨ r.val = 29 ∨ r.val = 30 ∨
      r.val = 31 ∨ r.val = 32 ∨ r.val = 33 ∨ (r.val = 34 ∨ r.val = 35) ∨ r.val = 36 := by decide +kernel
  rcases cases37 ⟨nr,by omega⟩ with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact tableFileCalls occ run ent call h cov next old
  · exact fstatRow read answer save ent call h cov next old
  · exact lstatSaved Tables.replyFrame answer save statTables ent call h cov next old
  · exact rmdirHandler occ run.answer ent call h cov next old
  · exact chdirHandler occ run.answer ent call h cov next old
  · exact getcwdRow read save ent call h cov next old
  · exact vmRow read answer ent call h cov next old
  · exact archHandler answer ent call h cov next old
  · exact forkHandler occ run.answer ent call h cov next old
  · exact handlerOfLive (select := fun nr => nr = 23) occ (execLive run) ent call h cov next old
  · exact wait4 ent call h cov next old
  · exact handlerOfLive (select := fun nr => nr = 25) occ leave ent call h cov next old
  · exact handlerOfLive (select := fun nr => nr = 26) occ kill ent call h cov next old
  · exact pipeHandler answer ent call h cov next old
  · exact fcntlHandler occ run.answer ent call h cov next old
  · exact polling ent call h cov next old
  · exact getpidSaved Tables.replyFrame answer ent call h cov next old
  · exact clockRow read save ent call h cov next old
  · exact randomRow read save ent call h cov next old
  exact serviceRows read answer ent call h cov next old

theorem tablesOfOccupied (occ : AtUser Occupied) : UserTables := by
  intro w e sig b j hb cov user
  have put : ProcessOutside.Release.Live.Put :=
    ProcessOutside.Release.Live.ofIntact ProcessOutside.inodePutIntact ⟨b.cpu.oracle,0⟩
  have along : ProcessOutside.Exec.ReleaseAlong :=
    ProcessOutside.Exec.releaseAlong ProcessOutside.Release.Live.exitRelease put
  have run := liveContinuations scheduleOf ProcessOutside.liftRecords Wait.waitFrames
    Poll.pollFrames (rejectByUser along ProcessOutside.Exec.cleanupMeta)
  have traps : TrapRow LiveTables :=
    faultRow (P := LiveTables) (fun fr old => old.frame fr) (fun old ha done => old.exit ha done)
      run.fault
  exact tablesOfHandlers (tableCalls occ run) (faultOfLive occ traps) hb cov user

end Kernel.Proofs.Direct.ProcessFiles.Regular
