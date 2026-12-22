import Kernel.Proofs.ProcessSwitchAll

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct Kernel.Proofs.Direct.ProcessSwitch
open Kernel.Proofs.Direct.RunGuardCold
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot)
open Kernel.Proofs.Direct.SlotModel.SysTransition (procWord)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {j k l : Nat} {i : Fin 16} {ip result : Addr}
  {owner : Option (Fin 16)} {ret : Addr} {R : Prop}

variable [Kernel.Proofs.NetworkConfig]

def OnRetry (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip result : Addr) (l : Nat) (R : Prop) : Prop :=
  ∀ {u ret idle first n flag k x t a}, j < k → t < l → i = roundSlot first n →
    SavedIssue w e sig b j i ip result 2 x →
    ParkHandler w e sig b u ret idle first n flag k x t a →
    ParkPrefix first n x.cpu.external →
    R ∨ ∃ m v y, t < v ∧ v ≤ l ∧
      ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
        t a m v y ∧ y.cpu.GPR[0] = kBlock

private theorem scanWorker (retry : OnRetry w e sig b j i ip result l R)
    (stop : ProcessView.User (traceWith e sig b) l i)
    (saved : SavedIssue w e sig b j i ip result 2 x) (edge : ScanEnd w e sig b owner ret k x)
    (lo : j < k) (hi : k ≤ l) :
    R ∨ PeerVisit e sig b (SavedIssue w e sig b j i ip result 2) k l := by
  suffices ∀ fuel : Nat, l < k + fuel →
      R ∨ PeerVisit e sig b (SavedIssue w e sig b j i ip result 2) k l from
    this (l+1) (by omega)
  intro fuel
  induction fuel generalizing k x owner ret with
  | zero => omega
  | succ fuel ih =>
    intro bound
    have advance {q c u pc} (kq : k ≤ q) (ql : q ≤ l)
        (old : SavedIssue w e sig b j i ip result 2 c)
        (actual : traceWith e sig b q = c) (pre : CoveredPrefix e sig b q)
        (plan : ScanPlan w e sig b u pc q c) :
        R ∨ PeerVisit e sig b (SavedIssue w e sig b j i ip result 2) k l := by
      obtain ⟨d,z,qd,dl,_,cut,fr⟩ := plan.byUser actual pre ql stop.1
      have stay := old.held (y := z) (ParkOutside.peer fr i).held
      rcases ih stay cut (by omega) dl (by omega) with done | ⟨p,dp,pl,user,held⟩
      · exact .inl done
      exact .inr ⟨p,by omega,pl,user,held⟩
    rcases edge with idle | ⟨idle,first,n,flag,entry,prev⟩ | ⟨v,facts,word,pick⟩
    · exact advance (Nat.le_refl _) hi saved idle.actual idle.covered (scanIdle idle)
    · obtain ⟨t,a,_,_,_,kt,tr,rl,h,out,_⟩ := retryByUser entry hi stop.1
      by_cases same : i = roundSlot first n
      · rcases retry lo (Nat.lt_of_lt_of_le tr rl) same saved h prev with
          done | ⟨_,_,_,tv,vl,again,blocked⟩
        · exact .inl done
        obtain ⟨q,c,vq,ql,after,held,plan⟩ :=
          saved.stillBlocked h prev again (fun _ => blocked) vl stop.1
        exact advance (by omega) ql held after.actual after.covered plan
      obtain ⟨q,c,rq,ql,after,held,plan⟩ :=
        saved.stillBlocked h prev out (fun eq => (same eq).elim) rl stop.1
      exact advance (by omega) ql held after.actual after.covered plan
    have ne : i ≠ v := by
      intro eq
      subst v
      exact absurd (saved.state.symm.trans word) (by decide)
    rcases peerStep (retainedIssue (.inr rfl)) saved stop hi ne facts pick word with
      visit | ⟨q,c,kq,ql,held,scan,round⟩
    · exact .inr visit
    have park := scan.parkFacts (fun _ no => nomatch no)
    exact advance (Nat.le_of_lt kq) (Nat.le_of_lt ql) held scan.actual scan.covered
      (scanRound park round)

private theorem peerWorker (retry : OnRetry w e sig b j i ip result l R)
    (stop : ProcessView.User (traceWith e sig b) l i)
    (cut : PeerCut w e sig b (SavedIssue w e sig b j i ip result 2) k l)
    (lo : j ≤ k) :
    R ∨ PeerVisit e sig b (SavedIssue w e sig b j i ip result 2) k l := by
  obtain ⟨t,y,kt,tl,held,u,pc,facts,approach⟩ := cut
  suffices ∃ d a, k < d ∧ d ≤ l ∧ SavedIssue w e sig b j i ip result 2 a ∧
      ScanEnd w e sig b u pc d a by
    obtain ⟨d,a,kd,dl,old,hit⟩ := this
    rcases scanWorker retry stop old hit (by omega) dl with done | ⟨p,dp,pl,user,same⟩
    · exact .inl done
    exact .inr ⟨p,by omega,pl,user,same⟩
  rcases approach with scan | ⟨v,run,pick⟩
  · obtain ⟨d,z,td,dl,_,hit,fr⟩ := scan.byUser facts.actual facts.covered tl stop.1
    exact ⟨d,z,by omega,dl,held.held (ParkOutside.peer fr i).held,hit⟩
  exact ⟨t,y,kt,tl,held,.inr (.inr ⟨v,facts,run,pick⟩)⟩

theorem resumeWorker (saved : SavedIssue w e sig b j i ip result 2 x)
    (parked : ParkedCaller w e sig b i k x) (lo : j < k) (hi : k ≤ l)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l)
    (retry : OnRetry w e sig b j i ip result l R) : R := by
  have boot := parked.scan.boot
  have sim := ProcessBoundary.replay (sig := sig) boot
  have stop := next.stop
  unfold ProcessView.User at stop
  rw [sim.state cov] at stop
  have first : PeerCut w e sig b (SavedIssue w e sig b j i ip result 2) j l :=
    ⟨k,x,lo,hi,saved,approachParked parked⟩
  rcases peerWorker retry stop first (Nat.le_refl _) with done | ⟨d,jd,dl,user,old⟩
  · exact done
  have away : ∀ t, d ≤ t → t < l → ¬ ProcessView.User (traceWith e sig b) t i := by
    intro t dt tl
    have miss := next.away t (by omega) tl
    unfold ProcessView.User at miss
    rw [sim.state (cov.mono (Nat.le_of_lt tl))] at miss
    exact miss
  have calls := ProcessSwitch.preservesIssues boot cov next
  refine peerVisits boot (sim.covered.mp cov) dl user stop away old
    (fun h src path ne => (h.peerUser src path ne).1) ?_
  rintro t v dt tl ne ⟨entry,route⟩ pending
  refine peerWorker (k := t) retry stop ?_ (by omega)
  rcases route with ⟨_,_,call⟩ | trap
  · exact calls ip result 2 (.inr rfl) (by omega) tl ne entry call pending
  exact faultCut (retainedIssue (.inr rfl)) entry trap ne pending tl stop.1

end Harness.Proofs.ProcessDisclosure.Capture
