import Kernel.Proofs.PipeRetryForward

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessPipeCall ProcessSwitch
open SlotModel.Schedule (roundSlot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {u : Option Slot} {ret ip : Addr}
  {d j k l : Nat} {p : Rings.Pipe} {wr : Bool} {i : Slot}

private theorem follow (peers : WaitingScans) (endpoint : BlockedEndpoint)
    (lift : LiftPlan) (receipts : Receipts)
    (wait : Awaiting w e sig b j i ip x) (atScan : ScanEnd w e sig b u ret d x)
    (jd : j < d) (dl : d ≤ l) (start : FirstUser (traceWith e sig b) k)
    (cov : CoveredPrefix e sig b l) (next : Next (traceWith e sig b) i j l)
    (issue : ScalarIssue (traceWith e sig b) k i j p wr)
    (stop : User (Checked.Execution.traceWith e sig b) l i) :
    Finished (traceWith e sig b) k j d l i p wr ∨
      PeerVisit e sig b (Awaiting w e sig b j i ip) d l := by
  suffices ∀ fuel : Nat, l < d + fuel →
      Finished (traceWith e sig b) k j d l i p wr ∨
        PeerVisit e sig b (Awaiting w e sig b j i ip) d l from this (l+1) (by omega)
  intro fuel
  induction fuel generalizing d x u ret with
  | zero => omega
  | succ fuel ih =>
    intro bound
    have more {q c u ret} (dq : d < q) (ql : q ≤ l)
        (old : Awaiting w e sig b j i ip c) (hit : ScanEnd w e sig b u ret q c) :
        Finished (traceWith e sig b) k j d l i p wr ∨
          PeerVisit e sig b (Awaiting w e sig b j i ip) d l := by
      rcases ih old hit (by omega) ql (by omega) with done | ⟨v,qv,vl,user,still⟩
      · exact .inl (done.earlier (Nat.le_of_lt dq))
      exact .inr ⟨v,by omega,vl,user,still⟩
    rcases atScan with idle | ⟨idle,idx,n,flag,entry,prev⟩ | ⟨v,facts,word,pick⟩
    · obtain ⟨q,c,dq,ql,path,hit,fr⟩ := (scanIdle idle).byUser idle.actual idle.covered dl stop.1
      exact more dq ql (wait.scan idle.boot.1 path fr) hit
    · by_cases same : i = roundSlot idx n
      · subst i
        obtain ⟨cost,pos,dispatch⟩ := entry.handler
        obtain ⟨t,a,_,tl,_,_,_,h⟩ := byUser dispatch (fun s => s.1.kernel)
          entry.facts.actual entry.facts.covered dl stop.1
        rcases retryWaiting endpoint lift receipts h prev wait jd tl start cov next issue with
          done | ⟨q,c,dq,ql,old,hit⟩
        · exact .inl done
        exact more dq ql old hit
      obtain ⟨q,c,dq,ql,old,hit⟩ := afterPeerRetry peers entry prev same wait dl stop.1
      exact more dq ql old hit
    have ne : i ≠ v := by
      intro eq
      subst v
      exact absurd (wait.saved.state.symm.trans word) (by decide)
    rcases peers.step wait stop dl ne facts pick word with visit | ⟨q,c,dq,ql,old,again,round⟩
    · exact .inr visit
    have park := again.parkFacts (fun _ no => nomatch no)
    obtain ⟨z,y,qz,zl,path,hit,fr⟩ := (scanRound park round).byUser
      again.actual again.covered (Nat.le_of_lt ql) stop.1
    exact more (by omega) zl (old.scan park.boot.1 path fr) hit

private theorem approachWaiting (peers : WaitingScans) (endpoint : BlockedEndpoint)
    (lift : LiftPlan) (receipts : Receipts)
    (wait : Awaiting w e sig b j i ip x) (approach : Approach w e sig b d x)
    (jd : j < d) (dl : d ≤ l) (start : FirstUser (traceWith e sig b) k)
    (cov : CoveredPrefix e sig b l) (next : Next (traceWith e sig b) i j l)
    (issue : ScalarIssue (traceWith e sig b) k i j p wr)
    (stop : User (Checked.Execution.traceWith e sig b) l i) :
    Finished (traceWith e sig b) k j d l i p wr ∨
      PeerVisit e sig b (Awaiting w e sig b j i ip) d l := by
  obtain ⟨u,ret,facts,again | ⟨v,run,pick⟩⟩ := approach
  · obtain ⟨q,c,dq,ql,path,hit,fr⟩ := again.byUser facts.actual facts.covered dl stop.1
    rcases follow peers endpoint lift receipts (wait.scan facts.boot.1 path fr) hit
        (by omega) ql start cov next issue stop with done | ⟨r,qr,rl,user,old⟩
    · exact .inl (done.earlier (Nat.le_of_lt dq))
    exact .inr ⟨r,by omega,rl,user,old⟩
  exact follow peers endpoint lift receipts wait (.inr (.inr ⟨v,facts,run,pick⟩))
    jd dl start cov next issue stop

theorem forwardScalarRetry (peers : WaitingScans) (endpoint : BlockedEndpoint)
    (lift : LiftPlan) (receipts : Receipts) : ScalarRetry := by
  intro w e sig b k j i ip d x p wr l park
  dsimp only
  intro wait jd dl start cov next issue
  have boot := park.scan.boot
  have sim := ProcessBoundary.replay (sig := sig) boot
  have stop := next.stop
  unfold User at stop
  rw [sim.state cov] at stop
  rcases approachWaiting peers endpoint lift receipts wait (approachParked park) jd dl
      start cov next issue stop with done | ⟨r,dr,rl,user,still⟩
  · exact done
  have away : ∀ v, r ≤ v → v < l → ¬ User (Checked.Execution.traceWith e sig b) v i := by
    intro v rv vl
    have miss := next.away v (by omega) vl
    unfold User at miss
    rw [sim.state (cov.mono (Nat.le_of_lt vl))] at miss
    exact miss
  change Finished (traceWith e sig b) k j d l i p wr
  refine peerVisits (P := Awaiting w e sig b j i ip) boot (sim.covered.mp cov) rl
    user stop away still (fun h src path ne => h.user src path ne) ?_
  intro t v rt tl ne visit pending
  obtain ⟨q,c,tq,ql,old,again⟩ := peers.visit boot cov next (by omega) tl ne visit pending
  rcases approachWaiting peers endpoint lift receipts old again (by omega) ql
      start cov next issue stop with done | ⟨z,qz,zl,here,kept⟩
  · exact .inl (done.earlier (by omega))
  exact .inr ⟨z,by omega,zl,here,kept⟩

end Kernel.Proofs.Direct.PipeRetry
