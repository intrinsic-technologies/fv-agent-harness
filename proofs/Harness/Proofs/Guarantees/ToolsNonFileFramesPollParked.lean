import Harness.Proofs.Guarantees.ToolsNonFileFramesPollRetry
import Harness.Proofs.Guarantees.ToolsNonFileFramesPollRescan
import Kernel.Proofs.ProcessSwitchTrapSaved

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessWorkspace.StartView.PollReturn
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot)
open Kernel.Proofs.Direct.SlotModel.SysTransition (procWord)
open Kernel.Proofs.Direct.SlotModel.Borrow.Poll (AtIssue issueReads retryPlanExact)
open Kernel.Proofs.Direct.ProcessSwitch
open Kernel.Proofs.Direct.RunGuardCold (ParkHandler ParkPrefix ParkedCaller)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b x : PlatformState} {i : Fin 16} {u : Option (Fin 16)}
  {j l d t first n : Nat} {ret ip : Addr} {idle flag : Bool}

local notation "run" => Kernel.Spec.Execution.traceWith e sig b
local notation "physical" => traceWith e sig b
local notation "covered" => Kernel.Spec.Execution.CoveredPrefix e sig b

def Pending (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) (x : PlatformState) : Prop :=
  ∃ q, AtIssue (traceWith e sig b) j i ((traceWith e sig b) q) ∧
    Waiting w e sig b j i ip (regRax ((traceWith e sig b) j).cpu) 2 q x

private theorem retry (h : ParkHandler w e sig b u ret idle first n flag d x t a)
    (prev : ParkPrefix first n x.cpu.external)
    (pending : Pending w e sig b j (roundSlot first n) ip x)
    (jd : j < d) (tl : t ≤ l) (cov : covered l)
    (next : ProcessView.Next run (roundSlot first n) j l) (nr : ProcessView.nr physical j = 30) :
    AtIssue physical j (roundSlot first n) (physical l) ∨
      ∃ q z, d < q ∧ q ≤ l ∧ Pending w e sig b j (roundSlot first n) ip z ∧
        ScanEnd w e sig b u ret q z := by
  have boot := h.facts.boot
  have elapsed := h.elapsed
  have user := (ProcessBoundary.visit boot cov next.stop).2.user.cpu.ready.slot.user.cpl
  have tree := (ProcessBoundary.visit boot (cov.mono (Nat.le_of_lt next.order))
    next.start).2.user.cpu.ready.slot.image.slots (roundSlot first n)
  obtain ⟨anchor,old,wait⟩ := pending
  obtain ⟨_,num,args,_⟩ := ProcessPipeCall.retryArguments wait.saved h
  have thirty : procWord (roundSlot first n) x.cpu.external 14 = 30 :=
    num.trans (BitVec.eq_of_toNat_eq nr)
  have nz := (ProcessBoundary.family.work.physical.cut boot h.facts.covered
    h.facts.seen).2.1.1.1.calibrated.nonzero
  rw [h.facts.actual] at nz
  obtain ⟨cost,pos,body⟩ := retryPlanExact h thirty nz
  obtain ⟨r,y,long,rl,_,actual,post,att⟩ := byUser body
    (fun edge => edge.1.1.1) h.facts.actual h.facts.covered tl user
  have back : RunGuardCold.ParkReturn w e sig b u ret idle flag
      (procWord (roundSlot first n) x.cpu.external 14) t a cost r y := by
    rw [thirty]
    exact post
  have done := att.extend args nr (issueReads old tree (wait.dispatch h).reads)
  by_cases block : y.cpu.GPR[0] = kBlock
  · obtain ⟨q,z,rq,ql,again,kept⟩ := wait.pollRescan h prev back block rl user
    refine .inr ⟨q,z,by omega,ql,⟨r,?_,kept⟩,again⟩
    rw [actual]
    exact done
  obtain ⟨z,_,land,frames,_⟩ := wait.wakeChosen h prev back block (by omega) rl cov next
  refine .inl ?_
  rw [land.actual]
  exact issueReads done tree (frames.reads _)

private theorem scan (pending : Pending w e sig b j i ip x)
    (atScan : ScanEnd w e sig b u ret d x) (jd : j < d) (dl : d ≤ l)
    (cov : covered l) (next : ProcessView.Next run i j l) (nr : ProcessView.nr physical j = 30)
    (stop : ProcessView.User physical l i) :
    AtIssue physical j i (physical l) ∨ PeerVisit e sig b (Pending w e sig b j i ip) d l := by
  suffices ∀ fuel : Nat, l < d + fuel →
      AtIssue physical j i (physical l) ∨ PeerVisit e sig b (Pending w e sig b j i ip) d l from
    this (l+1) (by omega)
  intro fuel
  induction fuel generalizing d x u ret with
  | zero => omega
  | succ fuel ih =>
    intro bound
    have more {q z u ret} (dq : d < q) (ql : q ≤ l) (old : Pending w e sig b j i ip z)
        (hit : ScanEnd w e sig b u ret q z) :
        AtIssue physical j i (physical l) ∨ PeerVisit e sig b (Pending w e sig b j i ip) d l := by
      rcases ih old hit (by omega) ql (by omega) with done | ⟨v,qv,vl,user,still⟩
      · exact .inl done
      exact .inr ⟨v,by omega,vl,user,still⟩
    obtain ⟨anchor,done,wait⟩ := pending
    rcases atScan with idle | ⟨idle,idx,n,flag,entry,prev⟩ | ⟨v,facts,word,pick⟩
    · obtain ⟨q,z,dq,ql,path,hit,fr⟩ := (scanIdle idle).byUser idle.actual idle.covered dl stop.1
      exact more dq ql ⟨anchor,done,wait.scan idle.boot.1 path fr⟩ hit
    · by_cases same : i = roundSlot idx n
      · subst i
        obtain ⟨_,_,dispatch⟩ := entry.handler
        obtain ⟨t,a,_,tl,_,_,_,h⟩ := byUser dispatch (fun step => step.1.kernel)
          entry.facts.actual entry.facts.covered dl stop.1
        rcases retry h prev ⟨anchor,done,wait⟩ jd tl cov next nr with answer | ⟨q,z,dq,ql,old,hit⟩
        · exact .inl answer
        exact more dq ql old hit
      obtain ⟨q,z,dq,ql,old,hit⟩ := wait.pollPeer entry prev same dl stop.1
      exact more dq ql ⟨anchor,done,old⟩ hit
    have ne : i ≠ v := by
      intro eq
      subst v
      exact absurd (wait.saved.state.symm.trans word) (by decide)
    rcases waitingPeerStep wait stop dl ne facts pick word with
        ⟨q,dq,ql,user,old⟩ | ⟨q,z,dq,ql,old,again,round⟩
    · exact .inr ⟨q,dq,ql,user,anchor,done,old⟩
    have park := again.parkFacts (fun _ no => nomatch no)
    obtain ⟨m,y,qm,ml,path,hit,fr⟩ := (scanRound park round).byUser
      again.actual again.covered (Nat.le_of_lt ql) stop.1
    exact more (by omega) ml ⟨anchor,done,old.scan park.boot.1 path fr⟩ hit

private theorem approach (pending : Pending w e sig b j i ip x)
    (app : Approach w e sig b d x) (jd : j < d) (dl : d ≤ l)
    (cov : covered l) (next : ProcessView.Next run i j l)
    (nr : ProcessView.nr physical j = 30) (stop : ProcessView.User physical l i) :
    AtIssue physical j i (physical l) ∨ PeerVisit e sig b (Pending w e sig b j i ip) d l := by
  obtain ⟨u,ret,facts,again | ⟨v,word,pick⟩⟩ := app
  · obtain ⟨q,z,dq,ql,path,hit,fr⟩ := again.byUser facts.actual facts.covered dl stop.1
    obtain ⟨anchor,done,wait⟩ := pending
    rcases scan (ip := ip) ⟨anchor,done,wait.scan facts.boot.1 path fr⟩ hit (by omega) ql cov next nr stop
        with answer | ⟨p,qp,pl,user,old⟩
    · exact .inl answer
    exact .inr ⟨p,by omega,pl,user,old⟩
  exact scan pending (.inr (.inr ⟨v,facts,word,pick⟩)) jd dl cov next nr stop

theorem parked (cuts : ImageCuts) (park : ParkedCaller w e sig b i d x)
    (pending : Pending w e sig b j i ip x) (jd : j < d) (dl : d ≤ l)
    (cov : covered l) (next : ProcessView.Next run i j l)
    (nr : ProcessView.nr physical j = 30) : AtIssue physical j i (physical l) := by
  have boot := park.scan.boot
  have sim := ProcessBoundary.replay (sig := sig) boot
  have stop := next.stop
  unfold ProcessView.User at stop
  rw [sim.state cov] at stop
  rcases approach pending (approachParked park) jd dl cov next nr stop with
      done | ⟨p,dp,pl,user,old⟩
  · exact done
  refine peerVisits (P := Pending w e sig b j i ip) boot (sim.covered.mp cov)
    pl user stop ?_ old ?_ ?_
  · intro v pv vl
    have away := next.away v (by omega) vl
    unfold ProcessView.User at away
    rw [sim.state (cov.mono (Nat.le_of_lt vl))] at away
    exact away
  · rintro _ _ _ _ _ ⟨anchor,done,wait⟩ src path ne
    exact ⟨anchor,done,wait.user src path ne⟩
  intro t v pt tl ne visit held
  obtain ⟨anchor,done,wait⟩ := held
  obtain ⟨q,z,tq,ql,kept,app⟩ :=
    cuts.waitingVisit boot cov next (.inr rfl) (by omega) tl ne visit wait
  rcases approach (ip := ip) ⟨anchor,done,kept⟩ app (by omega) ql cov next nr stop with
      answer | ⟨m,qm,ml,here,last⟩
  · exact .inl answer
  exact .inr ⟨m,by omega,ml,here,last⟩

end Harness.Proofs.ProcessWorkspace.StartView.PollReturn
