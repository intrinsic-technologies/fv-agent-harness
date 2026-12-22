import Kernel.Proofs.BlockedOriginRegular
import Kernel.Proofs.ProcessSwitchDispatch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessSwitch
open SlotModel.Schedule (stateWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option pp.structureInstances false

variable {R : TraceStates → Nat → Nat → Prop}

theorem scheduleWithFrames
    (refl : ∀ s k, R s k k)
    (trans : ∀ {s i j k}, i ≤ j → j ≤ k → R s i j → R s j k → R s i k)
    (scanStep : ∀ {w e sig b u k}, valid w →
      ParkScanTick w e sig u k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      R (traceWith e sig b) k (k+1))
    (wakeStep : ∀ {w e sig b v k}, valid w →
      ParkWakeTick v w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      R (traceWith e sig b) k (k+1))
    (retry : CallbackG R) (pick : ChoiceG R) : ScheduleG R := by
  intro w e sig b k x l cov user start old le inside
  have interval {i j} (ij : i ≤ j)
      (edges : ∀ q, i ≤ q → q < j → R (traceWith e sig b) q (q+1)) :
      R (traceWith e sig b) i j := by
    induction j with
    | zero =>
      have eq := Nat.eq_zero_of_le_zero ij
      subst i
      exact refl _ _
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le ij with eq | lt
      · subst i
        exact refl _ _
      exact trans (Nat.le_of_lt_succ lt) (Nat.le_succ j)
        (ih (Nat.le_of_lt_succ lt) fun q lo hi => edges q lo (by omega))
        (edges j (by omega) (Nat.lt_succ_self j))
  suffices ∀ fuel : Nat, l < k + fuel →
      R (traceWith e sig b) k l ∧ SleepersG w e sig b l (traceWith e sig b l) from
    this (l+1) (by omega)
  intro fuel
  induction fuel generalizing k x with
  | zero => intro bound; omega
  | succ fuel ih =>
    intro bound
    have later {d y} (kd : k < d) (dl : d ≤ l) (next : Approach w e sig b d y)
        (pending : SleepersG w e sig b d y) (prior : R (traceWith e sig b) k d) :
        R (traceWith e sig b) k l ∧ SleepersG w e sig b l (traceWith e sig b l) := by
      obtain ⟨tail,last⟩ := ih next pending dl (fun r lo hi => inside r (by omega) hi) (by omega)
      exact ⟨trans (Nat.le_of_lt kd) dl prior tail,last⟩
    have choose {d y u ret v} (kd : k ≤ d) (dl : d ≤ l)
        (facts : ParkFacts w e sig b u ret false d y)
        (run : stateWord y.cpu.external v = 1) (choice : ParkChoice v ret (view y))
        (pending : SleepersG w e sig b d y) (prior : R (traceWith e sig b) k d) :
        R (traceWith e sig b) k l ∧ SleepersG w e sig b l (traceWith e sig b l) := by
      rcases pick facts choice run dl (fun r lo hi => inside r (by omega) hi) cov user with
        ⟨done,frames⟩ | ⟨q,z,dq,ql,next,path,frames⟩
      · exact ⟨trans kd dl prior done,
          pending.carry dl (fun r lo hi => inside r (by omega) hi) frames⟩
      exact later (by omega) ql next (pending.carry (Nat.le_of_lt dq)
        (fun r lo hi => inside r (by omega) (by omega)) frames)
        (trans kd (Nat.le_of_lt dq) prior path)
    obtain ⟨u,ret,facts,path⟩ := start
    rcases path with scan | ⟨v,run,choice⟩
    · obtain ⟨d,y,kd,dl,ticks,stop,outside⟩ :=
        scan.byUser facts.actual facts.covered le user
      have prior := interval (Nat.le_of_lt kd) fun q lo hi =>
        scanStep facts.boot.1 ((ticks.traced facts.actual facts.covered).2.2 q lo hi)
      have pending : SleepersG w e sig b d y :=
        old.carry (Nat.le_of_lt kd) (fun r lo hi => inside r lo (by omega))
          (fun i _ => (ParkOutside.peer outside i).held.mono fun _ hp => hp.held)
      rcases stop with idle | ⟨idle,first,n,flag,entry,prev⟩ | ⟨v,after,run,choice⟩
      · have atIdle := idle.scan.parkFacts (fun v eq => (idle.sleeper (idle.active v eq)).2.2.1)
        exact later kd dl ⟨u,ret,atIdle,.inl (scanIdle idle)⟩ pending prior
      · obtain ⟨_,pos,dispatch⟩ := entry.handlerCutTrace
        obtain ⟨t,a,dt,tl,front,_,_,h,_⟩ := byUser dispatch
          (fun step => (parkDispatchScan step).root.1.1.1.priv.1)
          entry.facts.actual entry.facts.covered dl user
        have fd := (front.traced entry.facts.actual entry.facts.covered).2.2
        have routed := interval (show d ≤ t by omega) fun q lo hi =>
          scanStep facts.boot.1 (parkDispatchScan (fd q lo hi))
        obtain ⟨m,r,z,tr,rl,out,body⟩ := retry h pending prev tl cov user
        obtain ⟨_,len,advance⟩ := advanceFramesG h prev out
        obtain ⟨q,c,rq,ql,back,_,ready,next,frames⟩ := byUser advance
          (fun tick => (tick.checks (b := b) facts.boot.1).2.priv)
          out.facts.actual out.facts.covered rl user
        have tail := (back.traced out.facts.actual out.facts.covered).2.2
        have leave : R (traceWith e sig b) r q := by
          apply interval (by omega)
          intro p lo hi
          rcases tail p lo hi with ⟨_,step⟩ | wake
          · exact scanStep facts.boot.1 step
          exact wakeStep facts.boot.1 wake
        refine later (by omega) ql ⟨u,ret,ready,.inl next⟩
          (pending.carry (by omega) (fun p lo hi => inside p (by omega) (by omega)) frames) ?_
        exact trans (Nat.le_of_lt kd) (by omega) prior
          (trans (by omega) (by omega) routed (trans (Nat.le_of_lt tr) (by omega) body leave))
      exact choose (Nat.le_of_lt kd) dl after run choice pending prior
    exact choose (Nat.le_refl _) le facts run choice old (refl _ _)

theorem scheduleWithoutRows (pick : ChoiceG (fun _ _ _ => True)) :
    ScheduleG (fun _ _ _ => True) := by
  refine scheduleWithFrames (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ => trivial) ?_ pick
  intro w e sig b u ret idle first n flag d x t a l h _ _ tl _ user
  obtain ⟨m,pos,plan⟩ := retryPlan h
  obtain ⟨r,y,lo,hi,_,_,out⟩ := byUser plan (fun tick => tick.1.1.kernel)
    h.facts.actual h.facts.covered tl user
  exact ⟨m,r,y,by omega,hi,out,trivial⟩

end Kernel.Proofs.Direct.PipeRetry
