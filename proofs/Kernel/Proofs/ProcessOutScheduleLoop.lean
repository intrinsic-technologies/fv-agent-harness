import Kernel.Proofs.ProcessOutSchedulePlan
import Kernel.Proofs.ProcessOutScheduleRelation
import Kernel.Proofs.ProcessSwitchFault

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open ProcessSwitch (ScanPlan scanIdle scanAgain scanRound advancePeers)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k t first n : Nat} {u : Option (Fin 16)} {ret : Addr}
  {idle flag : Bool} {R : Relation} {T : Target}

theorem RowRelation.progress (rules : RowRelation R) {P : Check} {Q : Resume.Post}
    (plan : Resume.PlanCost e sig P n k x Q)
    (actual : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (le : k ≤ t) (step : ∀ {j}, P j (traceWith e sig b j) (traceWith e sig b (j+1))
      (obsWith e sig b j) → R (traceWith e sig b) j (j+1)) :
    R (traceWith e sig b) k t ∨ ∃ l y, k + n ≤ l ∧ l < t ∧
      R (traceWith e sig b) k l ∧ traceWith e sig b l = y ∧ Q l y := by
  have cut {l y} (path : Span e sig P k x l y) : R (traceWith e sig b) k l := by
    have ticks := (path.traced actual cov).2.2
    have lo := path.fold (fun r _ => k ≤ r) (Nat.le_refl _)
      (fun _ _ _ _ prev _ _ => Nat.le.step prev)
    suffices ∀ r, k ≤ r → r ≤ l → R (traceWith e sig b) k r from this l lo (Nat.le_refl _)
    intro r hr
    induction hr with
    | refl => exact fun _ => rules.refl _ _
    | @step j hj ih =>
      intro hi
      exact rules.trans hj (Nat.le_succ _) (ih (Nat.le_of_succ_le hi)) (step (ticks j hj hi))
  rcases plan.history.toPrefix t le with ⟨l,y,path,hi,_,lo,out⟩ | ⟨y,path⟩
  · rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · exact .inl (cut path)
    exact .inr ⟨l,y,lo,lt,cut path,(path.traced actual cov).2.1,out⟩
  exact .inl (cut path)

theorem RowRelation.advance (rules : RowRelation R) {v : Fin 16} (hw : valid w)
    (tick : ParkAdvanceTick v w e sig k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k)) : R (traceWith e sig b) k (k+1) := by
  rcases tick with ⟨_,scan⟩ | wake
  · exact rules.scan hw scan
  exact rules.wake hw wake

def Retries (R : Relation) (T : Target) : Prop :=
  ∀ {nr}, Assembly.Slice.RetryNumber nr → RetryCutOf R T nr

theorem retries (read : RetryCutOf R T 0) (write : RetryCutOf R T 1)
    (readv : RetryCutOf R T 2) (writev : RetryCutOf R T 3)
    (wait : RetryCutOf R T 24) (poll : RetryCutOf R T 30) : Retries R T := by
  intro nr h
  simp only [Assembly.Slice.RetryNumber, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact read
  · exact write
  · exact readv
  · exact writev
  · exact wait
  exact poll

def NextScan (R : Relation) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k t : Nat) : Prop :=
  R (traceWith e sig b) k t ∨
    ∃ l y u ret, k < l ∧ l < t ∧ R (traceWith e sig b) k l ∧
      traceWith e sig b l = y ∧ ScanPlan w e sig b u ret l y

theorem retrySteps (rules : RowRelation R) (calls : Retries R T)
    (p : ParkEntry w e sig b u ret idle first n flag k x)
    (prev : ParkPrefix first n x.cpu.external) (cov : CoveredPrefix e sig b t)
    (le : k ≤ t) (target : T (traceWith e sig b) t) : NextScan R w e sig b k t := by
  have hw := p.facts.boot.1
  obtain ⟨cost,_,plan⟩ := p.handlerCutTrace
  rcases rules.progress plan p.facts.actual p.facts.covered le
      (fun s => rules.scan hw (parkDispatchScan s)) with done | ⟨j,a,lo,jt,dispatch,_,_,h,_⟩
  · exact .inl done
  have kj : k ≤ j := by omega
  obtain ⟨_,words⟩ := p.saved
  rcases calls words.number h rfl cov (Nat.le_of_lt jt) target with
    done | ⟨m,l,y,jl,lt,body,out⟩
  · exact .inl (rules.trans kj (Nat.le_of_lt jt) dispatch done)
  have returned := rules.trans kj (Nat.le_of_lt jl) dispatch body
  obtain ⟨d,_,advance⟩ := advancePeers h prev out
  rcases rules.progress advance out.facts.actual out.facts.covered (Nat.le_of_lt lt)
      (fun s => rules.advance hw s) with
    done | ⟨q,z,lq,qt,wake,actual,facts,hit,prior,_⟩
  · exact .inl (rules.trans (by omega) (Nat.le_of_lt lt) returned done)
  exact .inr ⟨q,z,u,ret,by omega,qt,rules.trans (by omega) (by omega) returned wake,actual,
    scanAgain facts p.lt prior hit⟩

theorem restartSteps (out : RestartCutOf R w e sig b k t) : NextScan R w e sig b k t := by
  rcases out with done | ⟨d,y,kd,dt,keep,state,entry⟩
  · exact .inl done
  have facts := state.parkFacts (fun _ no => nomatch no)
  exact .inr ⟨d,y,none,_,kd,dt,keep,state.actual,scanRound facts entry⟩

theorem scanSteps (rules : RowRelation R) (calls : Retries R T) (choice : ChoiceCutOf R T)
    (hw : valid w) (scan : ScanPlan w e sig b u ret k x) (actual : traceWith e sig b k = x)
    (cov : CoveredPrefix e sig b t) (le : k ≤ t) (away : Away e sig b k t)
    (target : T (traceWith e sig b) t) : NextScan R w e sig b k t := by
  obtain ⟨m,pos,plan⟩ := scan
  rcases rules.progress plan actual (cov.mono le) le (fun s => rules.scan hw s) with
    done | ⟨l,y,lo,lt,head,atY,stop,_⟩
  · exact .inl done
  have kl : k < l := by omega
  have follow (next : NextScan R w e sig b l t) : NextScan R w e sig b k t := by
    rcases next with done | ⟨d,c,v,r,ld,dt,fr,act,next⟩
    · exact .inl (rules.trans (Nat.le_of_lt kl) (Nat.le_of_lt lt) head done)
    exact .inr ⟨d,c,v,r,by omega,dt,rules.trans (Nat.le_of_lt kl) (Nat.le_of_lt ld) head fr,
      act,next⟩
  rcases stop with poll | ⟨_,_,_,_,entry,prev⟩ | ⟨v,facts,run,pick⟩
  · exact .inr ⟨l,y,u,ret,kl,lt,head,atY,scanIdle poll⟩
  · exact follow (retrySteps rules calls entry prev cov (Nat.le_of_lt lt) target)
  exact follow (restartSteps (choice facts run pick cov (Nat.le_of_lt lt)
    (fun r hr => away r (Nat.le_trans (Nat.le_of_lt kl) hr)) target))

theorem throughScan (rules : RowRelation R) (calls : Retries R T) (choice : ChoiceCutOf R T)
    (hw : valid w) (scan : ScanPlan w e sig b u ret k x) (actual : traceWith e sig b k = x)
    (cov : CoveredPrefix e sig b t) (le : k ≤ t) (away : Away e sig b k t)
    (target : T (traceWith e sig b) t) : R (traceWith e sig b) k t := by
  suffices ∀ fuel : Nat, t < k + fuel → R (traceWith e sig b) k t from
    this (t+1) (by omega)
  intro fuel
  induction fuel generalizing k x u ret with
  | zero => omega
  | succ fuel ih =>
    intro bound
    rcases scanSteps rules calls choice hw scan actual cov le away target with
      done | ⟨l,y,u',ret',kl,lt,head,act,next⟩
    · exact done
    exact rules.trans (Nat.le_of_lt kl) (Nat.le_of_lt lt) head
      (ih next act (Nat.le_of_lt lt)
        (fun r hr => away r (Nat.le_trans (Nat.le_of_lt kl) hr)) (by omega))

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
