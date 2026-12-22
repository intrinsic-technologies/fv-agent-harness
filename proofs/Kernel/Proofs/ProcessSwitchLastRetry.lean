import Kernel.Proofs.ProcessSwitchWakeVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (roundSlot Rechecked retryWrite)
open SlotModel.SysTransition (procWord)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open Assembly.Slice (PeerFrame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a : PlatformState} {k l j m t r first n : Nat} {i : Fin 16} {u : Option (Fin 16)}
  {ret ip result : Addr} {idle flag : Bool}

def LastRetry (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip result : Addr) (l : Nat) : Prop :=
  ∃ u ret idle first n flag k x t a, j < k ∧ k < t ∧ t < l ∧
    i = roundSlot first n ∧ SavedIssue w e sig b j i ip result 2 x ∧
    ParkHandler w e sig b u ret idle first n flag k x t a ∧ ParkPrefix first n x.cpu.external ∧
    ∀ {m r y}, t < r → r ≤ l →
      ParkReturn w e sig b u ret idle flag result t a m r y →
      y.cpu.GPR[0] ≠ kBlock

theorem SavedIssue.retryVisit
    (s : SavedIssue w e sig b j i ip result 2 x) (endAt : ScanEnd w e sig b u ret k x)
    (lo : j < k) (hi : k ≤ l)
    (stop : ProcessView.User (traceWith e sig b) l i) :
    LastRetry w e sig b j i ip result l ∨
      PeerVisit e sig b (SavedIssue w e sig b j i ip result 2) k l := by
  suffices ∀ fuel : Nat, l < k + fuel → LastRetry w e sig b j i ip result l ∨
      PeerVisit e sig b (SavedIssue w e sig b j i ip result 2) k l from this (l+1) (by omega)
  intro fuel
  induction fuel generalizing k x u ret with
  | zero => omega
  | succ fuel ih =>
    intro bound
    have follow {q c u ret} (kq : k ≤ q) (ql : q ≤ l)
        (old : SavedIssue w e sig b j i ip result 2 c)
        (actual : traceWith e sig b q = c) (pre : CoveredPrefix e sig b q)
        (plan : ScanPlan w e sig b u ret q c) :
        LastRetry w e sig b j i ip result l ∨
          PeerVisit e sig b (SavedIssue w e sig b j i ip result 2) k l := by
      obtain ⟨d,z,qd,dl,_,cut,fr⟩ := plan.byUser actual pre ql stop.1
      have stay := old.held (y := z) (ParkOutside.peer fr i).held
      rcases ih stay cut (by omega) dl (by omega) with done | ⟨p,dp,pl,user,held⟩
      · exact .inl done
      exact .inr ⟨p,by omega,pl,user,held⟩
    rcases endAt with idle | ⟨idle,first,n,flag,entry,prev⟩ | ⟨v,facts,word,pick⟩
    · exact follow (Nat.le_refl _) hi s idle.actual idle.covered (scanIdle idle)
    · obtain ⟨t,a,m,r,y,kt,tr,rl,h,out,_⟩ := retryByUser entry hi stop.1
      by_cases no : i = roundSlot first n → y.cpu.GPR[0] = kBlock
      · obtain ⟨q,c,rq,ql,after,held,plan⟩ := s.stillBlocked h prev out no rl stop.1
        exact follow (by omega) ql held after.actual after.covered plan
      have same : i = roundSlot first n := Classical.byContradiction fun ne =>
        no fun eq => (ne eq).elim
      subst i
      have number := s.words.result.read
      by_cases again : ∃ m r y, t < r ∧ r ≤ l ∧
          ParkReturn w e sig b u ret idle flag result t a m r y ∧ y.cpu.GPR[0] = kBlock
      · obtain ⟨m',r',y',tr',rl',out',block⟩ := again
        have actual : ParkReturn w e sig b u ret idle flag
            (procWord (roundSlot first n) x.cpu.external 14) t a m' r' y' := by
          rw [show procWord (roundSlot first n) x.cpu.external 14 = result from number]
          exact out'
        obtain ⟨q,c,rq,ql,after,held,plan⟩ :=
          s.stillBlocked h prev actual (fun _ => block) rl' stop.1
        exact follow (by omega) ql held after.actual after.covered plan
      exact .inl ⟨u,ret,idle,first,n,flag,k,x,t,a,lo,kt,by omega,rfl,s,h,prev,
        fun {m r y} tr rl ret block => again ⟨m,r,y,tr,rl,ret,block⟩⟩
    have ne : i ≠ v := by
      intro eq
      subst v
      exact absurd (s.state.symm.trans word) (by decide)
    rcases peerStep (retainedIssue (.inr rfl)) s stop hi ne facts pick word with
      visit | ⟨q,c,kq,ql,held,scan,round⟩
    · exact .inr visit
    have park := scan.parkFacts (fun _ no => nomatch no)
    exact follow (Nat.le_of_lt kq) (Nat.le_of_lt ql) held scan.actual scan.covered
      (scanRound park round)

theorem retryCut
    (cut : PeerCut w e sig b (SavedIssue w e sig b j i ip result 2) k l)
    (lo : j ≤ k)
    (stop : ProcessView.User (traceWith e sig b) l i) :
    LastRetry w e sig b j i ip result l ∨
      PeerVisit e sig b (SavedIssue w e sig b j i ip result 2) k l := by
  obtain ⟨t,y,kt,tl,held,u,ret,facts,approach⟩ := cut
  suffices ∃ d a, k < d ∧ d ≤ l ∧ SavedIssue w e sig b j i ip result 2 a ∧
      ScanEnd w e sig b u ret d a by
    obtain ⟨d,a,kd,dl,old,hit⟩ := this
    rcases old.retryVisit hit (by omega) dl stop with done | ⟨p,dp,pl,user,same⟩
    · exact .inl done
    exact .inr ⟨p,by omega,pl,user,same⟩
  rcases approach with scan | ⟨v,run,pick⟩
  · obtain ⟨d,z,td,dl,_,hit,fr⟩ := scan.byUser facts.actual facts.covered tl stop.1
    exact ⟨d,z,by omega,dl,held.held (ParkOutside.peer fr i).held,hit⟩
  exact ⟨t,y,kt,tl,held,.inr (.inr ⟨v,facts,run,pick⟩)⟩

theorem SavedIssue.lastRetry (s : SavedIssue w e sig b j i ip result 2 x)
    (p : ParkedCaller w e sig b i k x) (lo : j < k) (hi : k ≤ l)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l)
    (calls : CallsKeep w e sig b i (SavedIssue w e sig b j i ip result 2) j l) :
    LastRetry w e sig b j i ip result l := by
  have boot := p.scan.boot
  have sim := ProcessBoundary.replay (sig := sig) boot
  have stop := next.stop
  unfold ProcessView.User at stop
  rw [sim.state cov] at stop
  have first : PeerCut w e sig b (SavedIssue w e sig b j i ip result 2) j l :=
    ⟨k,x,lo,hi,s,approachParked p⟩
  rcases retryCut first (Nat.le_refl _) stop with done | ⟨d,jd,dl,user,old⟩
  · exact done
  have away : ∀ t, d ≤ t → t < l → ¬ ProcessView.User (traceWith e sig b) t i := by
    intro t dt tl
    have miss := next.away t (by omega) tl
    unfold ProcessView.User at miss
    rw [sim.state (cov.mono (Nat.le_of_lt tl))] at miss
    exact miss
  refine peerVisits boot (sim.covered.mp cov) dl user stop away old
    (fun h src path ne => (h.peerUser src path ne).1) ?_
  rintro t v dt tl ne ⟨entry,route⟩ pending
  apply retryCut _ (by omega) stop
  rcases route with ⟨_,_,call⟩ | trap
  · exact calls (by omega) tl ne entry call pending
  exact faultCut (retainedIssue (.inr rfl)) entry trap ne pending tl stop.1

end Kernel.Proofs.Direct.ProcessSwitch
