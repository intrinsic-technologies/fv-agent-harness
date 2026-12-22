import Kernel.Proofs.ProcessPipeCallSleepUser
import Kernel.Proofs.ProcessPipeCallCompletion
import Kernel.Proofs.ProcessPipeFreshReceipt

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open ProcessSwitch PipeRetry
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

def ScheduledBy (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Slot) (j : Nat) (ip : Addr) (d : Nat) : Prop :=
  ∃ m a, j < m ∧ m ≤ d ∧ ScalarHandoff w e sig b i j ip m a

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Slot} {ip : Addr} {k j n d l : Nat}
  {p q : Rings.Pipe} {wr dir : Bool} {xs : List UInt8}
local notation "run" => traceWith e sig b
local notation "checked" => Checked.Execution.traceWith e sig b

private theorem beforeScan (fresh : StrongFreshScalar) (answer : AnswerReturns w e sig b)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (issued : IssuedCall w e sig b j i n ip)
    (first : FirstUser run k) (issue : ScalarIssue run k i j q dir)
    (lt : j < d) (early : ¬ ScheduledBy w e sig b i j ip d)
    (event : Commit run k d p wr xs) (hi : d < l) (cov : CoveredPrefix e sig b l) :
    Issuer pin run k d p wr xs i j ∧
      (∀ t, j < t → t < d → ∀ ys, ¬ Commit run k t p wr ys) ∧
      (Next run i j l → PipeResult (who run k) pin run k i j l p wr) := by
  rcases fresh entry issued first cov (Nat.lt_trans lt hi) issue with
    ⟨u,r,m,a,ur,rm,ml,path,peers,stop⟩ | ⟨kernel,attempt,only⟩
  · have jm := Nat.lt_trans path.entry.before (Nat.lt_trans ur rm)
    have dm : d < m := by
      apply Nat.lt_of_not_ge
      intro md
      apply early
      refine ⟨m,a,jm,md,ScalarHandoff.selected first issue path peers ?_⟩
      rcases stop with ⟨_,park,none⟩ | ⟨_,ready,_⟩
      · exact .inl ⟨park,none⟩
      exact .inr ⟨_,ready⟩
    obtain ⟨rfl,ud,dr⟩ := path.only d (Nat.le_of_lt lt) dm _ _ _ event
    obtain ⟨rfl,issuer⟩ := path.prefixOfCall.origin d ud dr _ _ event
    refine ⟨issuer,?_,?_⟩
    · intro t jt td ys prior
      obtain ⟨_,ut,tr⟩ := path.only t (Nat.le_of_lt jt) (Nat.lt_trans td dm) _ _ _ prior
      exact (Nat.ne_of_lt td) (path.prefixOfCall.once t ut tr d ud dr _ _ prior event)
    intro next
    rcases stop with ⟨_,_,empty⟩ | ⟨_,ready,wait,out⟩
    · exact (empty d ud dr _ event).elim
    have returned := freshAttemptReturn answer wait ready jm rm ml cov next
    exact AttemptResult.ofCommit (out next returned) ud dr event
  have eq := only d (Nat.le_of_lt lt) hi _ _ _ event
  subst q
  obtain ⟨rfl,issuer⟩ := attempt.origin d (Nat.le_of_lt lt) hi _ _ event
  refine ⟨issuer,?_,fun next => (kernel next.stop.1).elim⟩
  intro t jt td ys prior
  exact (Nat.ne_of_lt td) (attempt.once t (Nat.le_of_lt jt) (Nat.lt_trans td hi)
    d (Nat.le_of_lt lt) hi _ _ prior event)

theorem scalarAtChange (fresh : StrongFreshScalar) (other : StrongUnselectedFresh)
    (answer : AnswerReturns w e sig b)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (issued : IssuedCall w e sig b j i n ip) (small : nr checked j < 2) (lt : j < d)
    (first : FirstUser run k) (cov : CoveredPrefix e sig b (d+1))
    (event : Commit run k d p wr xs) (kernel : (checked d).cpu.CPL ≠ 3) :
    AtSource e sig b i j d ∨ ScheduledBy w e sig b i j ip d := by
  by_cases early : ScheduledBy w e sig b i j ip d
  · exact .inr early
  have sim : Refinement.Match e sig b := ProcessBoundary.replay entry.start.boot
  obtain ⟨call,dir,number⟩ := scalarInput entry issued small (cov.mono (by omega))
  by_cases selected : ∃ q, Endpoint run i j q dir
  · obtain ⟨q,endpoint⟩ := selected
    have start : k ≤ j := Nat.le_of_not_lt fun h => first.2 j h call.1
    have issue := scalarIssue entry.start.boot (cov.mono (by omega)) start call number endpoint
    refine .inl ⟨by rw [sim.state (cov.mono (Nat.le_succ d))]; exact kernel,?_⟩
    intro k' p' wr' ys init hit
    obtain rfl := init.unique first
    have atD := beforeScan fresh answer entry issued first issue lt early hit (Nat.lt_succ_self d) cov
    refine ⟨atD.1,fun _ => ⟨atD.2.1,?_⟩⟩
    intro l dl covered next
    exact (beforeScan fresh answer entry issued first issue lt early hit dl covered).2.2 next
  rcases other entry issued first cov (Nat.lt_succ_of_lt lt) number (fun q h => selected ⟨q,h⟩) with
    ⟨m,a,jm,md,quiet,peers,stop⟩ | cut
  · have le : m ≤ d := Nat.le_of_not_lt fun dm =>
      quiet d (Nat.le_of_lt lt) dm _ _ _ event
    exact .inr ⟨m,a,jm,le,ScalarHandoff.unselected first quiet peers stop⟩
  exact (cut.2 d (Nat.le_of_lt lt) (Nat.lt_succ_self d) _ _ _ event).elim

end Kernel.Proofs.Direct.ProcessPipeCall
