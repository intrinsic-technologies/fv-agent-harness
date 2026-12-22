import Kernel.Proofs.ProcessFilesDomainBoot
import Kernel.Proofs.ProcessFilesDomainRows
import Kernel.Proofs.ProcessFileRegularVisits
import Kernel.Proofs.ProcessFileRegularScheduler
import Kernel.Proofs.ProcessFileBlocksNumbers
import Kernel.Proofs.ProcessFileBlocksArch
import Kernel.Proofs.ProcessFileBlocksDevices
import Kernel.Proofs.ProcessFileBlocksQueries
import Kernel.Proofs.ProcessFileBlocksGetcwd
import Kernel.Proofs.ProcessFileBlocksFstat
import Kernel.Proofs.ProcessFilesDomainChdir
import Kernel.Proofs.ProcessFileBlocksFault
import Kernel.Proofs.ProcessFileBlocksExit
import Kernel.Proofs.ProcessFileBlocksForkRow
import Kernel.Proofs.ProcessFileBlocksVm
import Kernel.Proofs.ProcessFileBlocksKill
import Kernel.Proofs.ProcessFileBlocksPipeRow
import Kernel.Proofs.ProcessFileBlocksNetwork
import Kernel.Proofs.ProcessFileBlocksPoll
import Kernel.Proofs.ProcessFilesDomainWait
import Kernel.Proofs.ProcessFileSparseVector
import Kernel.Proofs.ProcessFileSparseRetry
import Kernel.Proofs.ProcessFilesWriteLeafMapped
import Kernel.Proofs.ProcessOutVectorMoves
import Kernel.Proofs.ProcessOutsideRescanLaw
import Kernel.Proofs.ProcessOutsideWaitSpec
import Kernel.Proofs.ProcessOutScheduleInstall
import Kernel.Proofs.ProcessExecCommitRun
import Kernel.Proofs.ProcessExecValidate
import Kernel.Proofs.FileExecResult

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution
open ProcessOutside.ScheduleProof
open Regular (Carries UserTarget)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

private theorem domainVector : ProcessOutside.VectorMoves Domain :=
  ProcessOutside.liftMoves (M := WriteLeaf.Moved) (P := Domain) WriteLeaf.movePlan (fun fr old => old.frame fr)
    (fun old fs move => old.moved fs move)

private theorem domainSchedule (law : ScheduleLaw (Carries Domain) UserTarget)
    (wait : WaitFrames) (poll : PollFrames) (reject : RejectByUser) :
    Regular.Continuations Domain := by
  have rules := Regular.schedulerRules Domain.scanFrame Domain.wakeFrame
  have position : PositionLaw (Carries Domain) := by
    intro s j fr old
    exact old.read (fr.mono fun _ hp => .inl hp)
  have fixed : FrameLaw SlotModel.SysSeek.ReadByte (Carries Domain) := by
    intro s k o h old
    exact old.read h.2.1
  have release : ReleaseLaw (Carries Domain) := by
    intro w e sig b i l j _
    dsimp only
    intro _ visit _ old
    exact old.releaseVisit (a := 0x123ff00) ⟨by decide,by decide⟩ visit
  exact Regular.scheduleRows law Domain.scanFrame Domain.wakeFrame Domain.retryRead
    (WriteLeaf.scalarRetry WriteLeaf.movePlan (fun old fs move => old.moved fs move))
    Domain.retryReadv (WriteLeaf.vectorRetry domainVector)
    (frameRetry (T := UserTarget) rules fixed wait) (frameRetry (T := UserTarget) rules fixed poll)
    (choicePositionLaw rules position (reject.cuts rules position release))

private theorem domainExec (resolve : ProcessPath.Plan) (safe : ProcessFilePool.SafeReply)
    (load : Exec.LoadWith FsRun.Metadata) (context : Exec.ContextWith FsRun.Metadata)
    (cleanup : Exec.CleanupWith FsRun.Metadata) (run : Regular.Continuations Domain) :
    Regular.CallRow Domain (fun nr => nr = 23) := by
  have commit : Exec.ToSchedule Domain :=
    Exec.scheduleStages load context cleanup Domain.execTransfer
  have dead : Exec.AfterExit Domain := by
    intro w e sig b j i r x l ent stop cov next lo hi old
    exact run.exit ent stop.1 stop.2.1 cov next lo hi old
  intro w e sig b j i n ip l ent call nr cov next old
  exact Exec.execRow resolve Exec.validate safe Domain.execUnmodified
    Domain.execCommit run.answer (Exec.afterCommit commit run.fresh dead) ent call nr cov next old

theorem domainFromPlans {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} (resolve : ProcessPath.DomainPlan)
    (safe : ProcessFilePool.SafeReply) (load : Exec.LoadWith FsRun.Metadata)
    (context : Exec.ContextWith FsRun.Metadata) (cleanup : Exec.CleanupWith FsRun.Metadata)
    (law : ScheduleLaw (Carries Domain) UserTarget)
    (wait : WaitFrames) (poll : PollFrames) (reject : RejectByUser) :
    DomainAtCall w e sig b := by
  have run := domainSchedule law wait poll reject
  have read : ∀ {m n}, Frame SlotModel.SysSeek.ReadByte m n → Domain m → Domain n :=
    fun fr old => old.read fr
  have metadata : ∀ {m n}, Frame FsRun.Metadata m n → Domain m → Domain n :=
    fun fr old => old.frame fr
  have scalar : Regular.ScalarRow Domain := Regular.scalar Domain.replyFrame run.answer
  have wait4 : Regular.CallRow Domain (fun nr => nr = 24) :=
    Regular.waitRow read Domain.replyFrame Domain.wakeFrame run.answer run.park
  have polling : Regular.CallRow Domain (fun nr => nr = 30) :=
    Regular.pollRow read Domain.replyFrame Domain.wakeFrame run.answer run.park
  have fault : Regular.TrapRow Domain :=
    Regular.faultRow read (fun old ha done => old.exit ha done) run.fault
  have leave : Regular.CallRow Domain (fun nr => nr = 25) :=
    Regular.exitRow read (fun old ha done => old.exit ha done) run.exit
  have kill : Regular.CallRow Domain (fun nr => nr = 26) :=
    Regular.killRow read (fun old ha done => old.exit ha done) run.answer
  have fork : Regular.CallRow Domain (fun nr => nr = 22) := by
    intro w e sig b j i n ip l ent call nr cov next prior
    refine Regular.forkRow (P := Domain) metadata ?_ run.answer ent call nr cov next prior
    intro r v small old
    exact old.store small _ (SlotModel.ProcessRun.openRefs_addr small)
      (by decide) (.inr (.inl (by decide)))
  have image : Regular.CallRow Domain (fun nr => nr = 23) :=
    domainExec resolve.plan safe load context cleanup run
  have writev : Regular.CallRow Domain (fun nr => nr = 3) :=
    WriteLeaf.vectorCallRow Domain.replyFrame domainVector scalar
      (Regular.blocked Domain.wakeFrame run.park)
  intro slot tick hb cover source
  refine domainOfUsers (Regular.atUser (P := Domain) domainStart domainFramed ?_ fault) hb cover source
  intro w e sig b j i n ip l ent call _ cov next old
  let nr := (regRax (Checked.Execution.traceWith e sig b j).cpu).toNat
  by_cases high : 37 ≤ nr
  · exact Regular.unknownRow metadata run.answer ent call high cov next old
  have cases37 : ∀ r : Fin 37, r.val ∈ [0,1,2,4,5,6,8,10,11,12,14,15,28] ∨
      r.val = 3 ∨ r.val = 7 ∨ r.val = 9 ∨ r.val = 13 ∨ r.val = 16 ∨ r.val = 17 ∨
      (r.val = 18 ∨ r.val = 19 ∨ r.val = 20) ∨ r.val = 21 ∨ r.val = 22 ∨ r.val = 23 ∨
      r.val = 24 ∨ r.val = 25 ∨ r.val = 26 ∨ r.val = 27 ∨ r.val = 29 ∨ r.val = 30 ∨
      r.val = 31 ∨ r.val = 32 ∨ r.val = 33 ∨ (r.val = 34 ∨ r.val = 35) ∨ r.val = 36 := by decide +kernel
  rcases cases37 ⟨nr,by omega⟩ with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Domain.fileCalls resolve run.answer run.park ent call h cov next old
  · exact writev ent call h cov next old
  · exact Regular.fstatRow read run.answer scalar ent call h cov next old
  · exact Regular.lstatRow metadata run.answer scalar ent call h cov next old
  · exact Regular.rmdirDomain run.answer ent call h cov next old
  · exact Regular.chdirDomain run.answer ent call h cov next old
  · exact Regular.getcwdRow read scalar ent call h cov next old
  · exact Regular.vmRow read run.answer ent call h cov next old
  · exact Regular.archRow metadata run.answer ent call h cov next old
  · exact fork ent call h cov next old
  · exact image ent call h cov next old
  · exact wait4 ent call h cov next old
  · exact leave ent call h cov next old
  · exact kill ent call h cov next old
  · exact Regular.pipe2Metadata metadata run.answer ent call h cov next old
  · exact Regular.fcntlRow metadata run.answer ent call h cov next old
  · exact polling ent call h cov next old
  · exact Regular.getpidRow metadata run.answer ent call h cov next old
  · exact Regular.clockRow read scalar ent call h cov next old
  · exact Regular.randomRow read scalar ent call h cov next old
  exact Regular.serviceRows read run.answer ent call h cov next old

end Kernel.Proofs.Direct.ProcessFiles
