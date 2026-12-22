import Kernel.Proofs.ProcessSwitchReadyVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (roundSlot Rechecked retryWrite)
open SlotModel.SysTransition (procWord)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a : PlatformState} {k l j m t r first n : Nat} {i : Fin 16} {u : Option (Fin 16)}
  {ret ip result : Addr} {idle flag : Bool}

theorem SavedIssue.again (s : SavedIssue w e sig b j (roundSlot first n) ip result 2 x)
    (h : ParkHandler w e sig b u ret idle first n flag k x t a)
    (prev : ParkPrefix first n x.cpu.external)
    (out : ParkReturn w e sig b u ret idle flag
      (procWord (roundSlot first n) x.cpu.external 14) t a m r y)
    (blocked : y.cpu.GPR[0] = kBlock) :
    ParkTraceCosted (roundSlot first n) w e sig (fun q c =>
      ParkFacts w e sig b u ret false q c ∧ Rechecked idle first n ret 0x2085f0 (view c) ∧
      NoRunBefore first n c.cpu.external ∧
      SavedIssue w e sig b j (roundSlot first n) ip result 2 c) r y := by
  have plan := (h.restoreTrace prev out).map (Q := ParkAdvanceTick (roundSlot first n) w e sig)
    fun _ _ _ _ _ step => .inl ⟨u,step⟩
  refine parkTraceAfter plan (by split <;> decide) ?_
  rintro q z ⟨path,_,restore,facts,_,_,_⟩
  have kept := Frames.scan h.facts.boot.1 path
    (restore.frame.mono fun _ hp => ParkOutside.retry idle hp) (roundSlot first n)
  have old := s.retry h out restore
  refine ⟨_,(old.checkWakeTrace facts restore.cursor restore.pc restore.sp).weaken ?_⟩
  rintro d c ⟨after,hit,fr,post⟩
  have no : ¬ retryWrite z.cpu.external (roundSlot first n) z.cpu.GPR[0] :=
    fun yes => yes.2 (restore.result.trans blocked)
  rw [ite_eq_right no] at post
  exact ⟨after,hit,beforeRescan h prev out (kept.trans fr),post.2⟩

theorem SavedIssue.stillBlocked (s : SavedIssue w e sig b j i ip result 2 x)
    (h : ParkHandler w e sig b u ret idle first n flag k x t a)
    (prev : ParkPrefix first n x.cpu.external)
    (out : ParkReturn w e sig b u ret idle flag
      (procWord (roundSlot first n) x.cpu.external 14) t a m r y)
    (no : i = roundSlot first n → y.cpu.GPR[0] = kBlock)
    (le : r ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ q c, r < q ∧ q ≤ l ∧ ParkFacts w e sig b u ret false q c ∧
      SavedIssue w e sig b j i ip result 2 c ∧ ScanPlan w e sig b u ret q c := by
  by_cases same : i = roundSlot first n
  · subst i
    obtain ⟨_,pos,plan⟩ := s.again h prev out (no rfl)
    obtain ⟨q,c,lo,hi,_,_,facts,hit,prior,held⟩ := byUser plan
      (fun step => (step.checks (b := b) h.facts.boot.1).2.priv)
      out.facts.actual out.facts.covered le user
    exact ⟨q,c,by omega,hi,facts,held,scanAgain facts h.entry.lt prior hit⟩
  obtain ⟨_,pos,plan⟩ := advancePeers h prev out
  obtain ⟨q,c,lo,hi,_,_,facts,hit,prior,_,other⟩ := byUser plan
    (fun step => (step.checks (b := b) h.facts.boot.1).2.priv)
    out.facts.actual out.facts.covered le user
  have kept := (retryPeerFrame h out (.inr s.state)).trans (other i same)
  exact ⟨q,c,by omega,hi,facts,s.held kept.held,scanAgain facts h.entry.lt prior hit⟩

def Woken (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip result : Addr) (l : Nat) : Prop :=
  ∃ u ret idle first n flag k x t a m r y z, j < k ∧ k < t ∧ t < r ∧ r < l ∧
    i = roundSlot first n ∧ SavedIssue w e sig b j i ip result 2 x ∧
    ParkHandler w e sig b u ret idle first n flag k x t a ∧ ParkPrefix first n x.cpu.external ∧
    ParkReturn w e sig b u ret idle flag (procWord i x.cpu.external 14) t a m r y ∧
    y.cpu.GPR[0] ≠ kBlock ∧ Returned w e sig b j i ip y.cpu.GPR[0] l z ∧
    Frames i y z ∧ FetchClear z

theorem SavedIssue.blockedVisit
    (s : SavedIssue w e sig b j i ip result 2 x) (endAt : ScanEnd w e sig b u ret k x)
    (lo : j < k) (hi : k ≤ l) (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l)
    (stop : ProcessView.User (traceWith e sig b) l i) :
    Woken w e sig b j i ip result l ∨
      PeerVisit e sig b (SavedIssue w e sig b j i ip result 2) k l := by
  suffices ∀ fuel : Nat, l < k + fuel → Woken w e sig b j i ip result l ∨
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
        Woken w e sig b j i ip result l ∨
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
      have yes : y.cpu.GPR[0] ≠ kBlock := fun eq => no fun _ => eq
      have wait : Waiting w e sig b j (roundSlot first n) ip result 2 k x :=
        ⟨s,by rw [entry.facts.actual]; exact Frame.refl _⟩
      obtain ⟨z,less,land,frames,clear⟩ :=
        wait.wakeChosen h prev out yes (by omega) rl cov next
      exact .inl ⟨u,ret,idle,first,n,flag,k,x,t,a,m,r,y,z,lo,kt,tr,less,rfl,s,h,prev,out,
        yes,land,frames,clear⟩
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

end Kernel.Proofs.Direct.ProcessSwitch
