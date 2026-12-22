import Kernel.Proofs.ProcessPipeVectorFreshRegularRoute
import Kernel.Proofs.ProcessSwitchImageSimple

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVector.Regular
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold (AnswerReady)
open RunGuardCold.Fresh (Replied FreshKeep)
open Assembly.Slice (UserResources RetryNumber)
open ProcessSwitch (Waiting SavedIssue)
open ProcessPipeCall (DispatchRoute FreshPeers freshIssueQuiet)
open PipeRetry (Bound)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k j d n l : Nat} {i : Slot} {ip : Addr}

theorem freeThrough (bodies : LoggedBodies) (counts : CountBodies)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (first : FirstUser (Execution.traceWith e sig b) k)
    (num : nr (Execution.traceWith e sig b) j = 3)
    (file : File (Execution.traceWith e sig b j) i)
    (lt : j < d) (bound : Bound e sig b d) :
    ∃ t, j+1 < t ∧ t ≤ d ∧ CoveredPrefix e sig b t ∧
      Free w e sig b j i ip t (traceWith e sig b t) ∧ Silent (Execution.traceWith e sig b) k j t := by
  have sim := ProcessBoundary.replay (sig := sig) entry.here.boot
  have atJ := sim.state ((sim.covered.mpr call.covered).mono (Nat.le_succ j))
  have raw : (regRax (traceWith e sig b j).cpu).toNat = 3 := by
    have eq := num
    unfold nr at eq
    rw [atJ] at eq
    exact eq
  obtain ⟨u,lo,hi,front,start⟩ := dispatchThrough (dir := true) entry call raw lt bound
  have route : DispatchRoute w e sig b j i ip u (traceWith e sig b u) := start.2
  have prev := route.away entry
  have cv := (route.ticks.traced (b₀ := b) rfl call.covered).1
  have issue := start.issue (dir := true) entry call first num
  obtain ⟨cost,pos,plan⟩ := start.loggedRun entry call issue raw bodies
  have early {r x} (path : Span e sig (LoggedStep (Execution.traceWith e sig b) k j i true)
      u (traceWith e sig b u) r x) : r ≤ d := by
    apply Nat.le_of_not_lt
    intro dr
    cases bound with
    | user _ user => exact absurd (((path.traced rfl cv).2.2 d hi dr).2.symm.trans user) (by decide)
    | change other _ event _ =>
      rw [other.unique first] at event
      exact silentBody sim cv (by omega) file prev front path d (by omega) dr _ _ _ event
  rcases plan.until (Nat.le_succ_of_le hi) with ⟨r,x,path,len,_,rp,frames⟩ | ⟨x,path⟩
  · have rd := early path
    obtain ⟨full,eq,_⟩ := path.traced rfl cv
    subst x
    have quiet := silentBody sim cv (by omega) file prev front path
    by_cases block : (view (traceWith e sig b r)).regs[0] = kBlock
    · have eligible : RetryNumber (regRax (traceWith e sig b j).cpu) := by
        rw [show regRax (traceWith e sig b j).cpu = 3 from BitVec.eq_of_toNat_eq raw]
        unfold RetryNumber
        decide
      have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
      have ready := rp.blocked entry.here entry.src chk call (cost := 1) (by decide)
        (by omega) eligible block
      obtain ⟨m,lower,upper,_,tail,_,saved,_⟩ :=
        quietThrough sim bound (ProcessSwitch.blockTrace call.start rp ready)
          (fun s => s.raw.kernel.priv.1) (fun s => s.raw.files) rfl full rd
      have reg := file
      rw [atJ] at reg
      obtain ⟨_,_,countPlan⟩ := counts entry call start raw reg
      obtain ⟨t,jt,tm,cov,out⟩ := freeByPark countPlan cv lo (by omega) (by omega) rp saved.state
      exact ⟨t,jt,by omega,cov,out,fun q jq qt =>
        quiet.extend tail q jq (Nat.lt_of_lt_of_le qt tm)⟩
    exact ⟨r,by omega,rd,full,⟨rp,block,frames⟩,quiet⟩
  exact (Nat.not_succ_le_self _ (early path)).elim

def Answer (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k j : Nat) (i : Slot) (ip : Addr) (l : Nat) : Prop :=
  ∃ m a, j < m ∧ m ≤ l ∧ Silent (Execution.traceWith e sig b) k j m ∧
    FreshPeers (Execution.traceWith e sig b) i j a ∧
    ∃ value r, AnswerReady w e sig b (UserResources w) i value m a ∧
      Waiting w e sig b j i ip value 1 r a

theorem answerThrough (bodies : LoggedBodies) (counts : CountBodies)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (first : FirstUser (Execution.traceWith e sig b) k)
    (num : nr (Execution.traceWith e sig b) j = 3)
    (file : File (Execution.traceWith e sig b j) i)
    (lt : j < d) (dl : d ≤ l) (bound : Bound e sig b d) : Answer w e sig b k j i ip l := by
  obtain ⟨r,lo,hi,cv,⟨rp,free,frames⟩,quiet⟩ :=
    freeThrough bodies counts entry call first num file lt bound
  have sim := ProcessBoundary.replay (sig := sig) entry.here.boot
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  have ans := SlotModel.RandomRow.Replied.answerFramed (cost := 1)
    call.env entry.here entry.src chk call rp lo free
  obtain ⟨m,lower,upper,path,tail,pick,res,fr⟩ :=
    quietThrough sim bound ans (fun s => (s.guarded entry.here.boot.1).priv)
      (fun s => s.1.1.1.files) rfl cv hi
  have reads := ProcessFiles.replyReads call.env entry.here.boot.1 path
  have ready := pick.ready (R := UserResources w) (by decide) res
  refine ⟨m,_,by omega,by omega,quiet.extend tail,?_,_,r,ready,
    SavedIssue.pick pick,reads i⟩
  intro v ne
  rw [sim.state ((sim.covered.mpr call.covered).mono (Nat.le_succ j))]
  exact ⟨(FreshKeep.held fr ne).mono (fun _ h => h.held),(frames v (.inl ne)).trans (reads v),
    FreshKeep.fx fr v,ProcessSwitch.answerOwner ready ne⟩

theorem ofBodies (bodies : LoggedBodies) (counts : CountBodies) : RegularVector := by
  intro w e sig b k j i n ip l entry call
  dsimp only
  intro first cov lt num file
  have sim := ProcessBoundary.replay (sig := sig) entry.here.boot
  have finish {d} (jd : j < d) (dl : d ≤ l) (bound : Bound e sig b d) :=
    answerThrough bodies counts entry call first num file jd dl bound
  by_cases user : (Execution.traceWith e sig b l).cpu.CPL = 3
  · rw [sim.state cov] at user
    exact .inl (finish lt (Nat.le_refl _) (.user (sim.covered.mp cov) user))
  by_cases none : Silent (Execution.traceWith e sig b) k j l
  · exact .inr ⟨user,none⟩
  left
  apply Classical.byContradiction
  intro absent
  apply none
  intro t lo hi p wr xs event
  rcases Nat.lt_or_eq_of_le lo with jt | eq
  · have pre := cov.mono hi
    by_cases atUser : (traceWith e sig b t).cpu.CPL = 3
    · exact absent (finish jt (Nat.le_of_lt hi)
        (.user ((sim.covered.mp pre).mono (Nat.le_succ _)) atUser))
    exact absent (finish jt (Nat.le_of_lt hi) (.change first pre event atUser))
  subst t
  exact (freshIssueQuiet sim call).noCommit (Nat.le_refl _) (Nat.lt_succ_self _) event

end Kernel.Proofs.Direct.ProcessPipeVector.Regular
