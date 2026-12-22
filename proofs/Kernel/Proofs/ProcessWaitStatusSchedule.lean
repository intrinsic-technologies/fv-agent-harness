import Kernel.Proofs.ProcessWaitStatusFrame
import Kernel.Proofs.PipeRetryPeers
import Kernel.Proofs.ProcessPipeCallArgs

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessWaitStatus
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open RunGuardCold ProcessSwitch
open PipeRetry (Awaiting WaitingScans afterPeerRetry)
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option pp.structureInstances false

def RetryPlan : Prop :=
  ∀ {w e sig b u ret idle first n flag d x t a},
    ParkHandler w e sig b u ret idle first n flag d x t a →
    procWord (roundSlot first n) x.cpu.external 14 = 24 →
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (ParkTick w e sig b) m t a
      (fun r y => ParkReturn w e sig b u ret idle flag 24 t a m r y ∧
        Attempt (roundSlot first n) a y)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a : PlatformState} {u : Option (Fin 16)} {ret ip : Addr}
  {idle flag : Bool} {first n d t j l : Nat} {i : Fin 16}

local notation "checked" => Checked.Execution.traceWith e sig b
local notation "run" => traceWith e sig b

def ReturnedFrame (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (i : Fin 16) (j l : Nat) : Prop :=
  let s := Checked.Execution.traceWith e sig b
  ProcessView.Frame i (s j) (s l) (ProcessView.Buffer (s j) i (s j).cpu.GPR[6].toNat 4)

private theorem retry (plan : RetryPlan)
    (h : ParkHandler w e sig b u ret idle first n flag d x t a)
    (prev : ParkPrefix first n x.cpu.external)
    (wait : Awaiting w e sig b j (roundSlot first n) ip x)
    (jd : j < d) (tl : t ≤ l) (cov : CoveredPrefix e sig b l)
    (next : ProcessView.Next run (roundSlot first n) j l)
    (num : regRax (checked j).cpu = 24)
    (tree : UserState.Tree (checked j).cpu.external (roundSlot first n)) :
    ReturnedFrame e sig b (roundSlot first n) j l ∨
      ∃ q c, d < q ∧ q ≤ l ∧ Awaiting w e sig b j (roundSlot first n) ip c ∧
        ScanEnd w e sig b u ret q c := by
  have dt := h.elapsed
  have user := (ProcessBoundary.visit h.facts.boot cov next.stop).2.user.cpu.ready.slot.user.cpl
  have saved := wait.saved
  rw [(ProcessBoundary.replay h.facts.boot).state (cov.mono (Nat.le_of_lt next.order))] at saved
  obtain ⟨_,number,args,_⟩ := ProcessPipeCall.retryArguments saved h
  have nr : procWord (roundSlot first n) x.cpu.external 14 = 24 := number.trans num
  obtain ⟨m,pos,body⟩ := plan h nr
  obtain ⟨r,y,early,rl,_,_,out,fr⟩ := byUser body (fun tick => tick.1.1.kernel)
    h.facts.actual h.facts.covered tl user
  have actual : ParkReturn w e sig b u ret idle flag
      (procWord (roundSlot first n) x.cpu.external 14) t a m r y := by
    rw [nr]
    exact out
  by_cases block : y.cpu.GPR[0] = kBlock
  · obtain ⟨q,c,rq,ql,_,again⟩ := wait.retryScan h prev actual fr.blocked rl user
    rw [ite_eq_left block] at again
    exact .inr ⟨q,c,by omega,ql,again.2,again.1⟩
  obtain ⟨z,_,land,frames,_⟩ := wait.wakeChosen h prev actual block (by omega) rl cov next
  left
  unfold ReturnedFrame
  dsimp only
  rw [land.actual]
  exact fr.finish tree args.ptr (wait.dispatch h).reads (frames.reads _)

private theorem follow (peers : WaitingScans) (plan : RetryPlan)
    (wait : Awaiting w e sig b j i ip x) (atScan : ScanEnd w e sig b u ret d x)
    (jd : j < d) (dl : d ≤ l) (cov : CoveredPrefix e sig b l)
    (next : ProcessView.Next run i j l) (num : regRax (checked j).cpu = 24)
    (tree : UserState.Tree (checked j).cpu.external i) (stop : ProcessView.User checked l i) :
    ReturnedFrame e sig b i j l ∨ PeerVisit e sig b (Awaiting w e sig b j i ip) d l := by
  suffices ∀ fuel : Nat, l < d + fuel →
      ReturnedFrame e sig b i j l ∨ PeerVisit e sig b (Awaiting w e sig b j i ip) d l from
    this (l+1) (by omega)
  intro fuel
  induction fuel generalizing d x u ret with
  | zero => omega
  | succ fuel ih =>
    intro bound
    have more {q c u ret} (dq : d < q) (ql : q ≤ l)
        (old : Awaiting w e sig b j i ip c) (hit : ScanEnd w e sig b u ret q c) :
        ReturnedFrame e sig b i j l ∨ PeerVisit e sig b (Awaiting w e sig b j i ip) d l := by
      rcases ih old hit (by omega) ql (by omega) with done | ⟨v,qv,vl,user,still⟩
      · exact .inl done
      exact .inr ⟨v,by omega,vl,user,still⟩
    rcases atScan with idle | ⟨idle,idx,n,flag,entry,prev⟩ | ⟨v,facts,word,pick⟩
    · obtain ⟨q,c,dq,ql,path,hit,fr⟩ := (scanIdle idle).byUser idle.actual idle.covered dl stop.1
      exact more dq ql (wait.scan idle.boot.1 path fr) hit
    · by_cases same : i = roundSlot idx n
      · subst i
        obtain ⟨_,_,dispatch⟩ := entry.handler
        obtain ⟨t,a,_,tl,_,_,_,h⟩ := byUser dispatch (fun s => s.1.kernel)
          entry.facts.actual entry.facts.covered dl stop.1
        rcases retry plan h prev wait jd tl cov next num tree with done | ⟨q,c,dq,ql,old,hit⟩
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

private theorem approach (peers : WaitingScans) (plan : RetryPlan)
    (wait : Awaiting w e sig b j i ip x) (app : Approach w e sig b d x)
    (jd : j < d) (dl : d ≤ l) (cov : CoveredPrefix e sig b l)
    (next : ProcessView.Next run i j l) (num : regRax (checked j).cpu = 24)
    (tree : UserState.Tree (checked j).cpu.external i) (stop : ProcessView.User checked l i) :
    ReturnedFrame e sig b i j l ∨ PeerVisit e sig b (Awaiting w e sig b j i ip) d l := by
  obtain ⟨u,ret,facts,again | ⟨v,ready,pick⟩⟩ := app
  · obtain ⟨q,c,dq,ql,path,hit,fr⟩ := again.byUser facts.actual facts.covered dl stop.1
    rcases follow peers plan (wait.scan facts.boot.1 path fr) hit (by omega) ql cov next num tree
        stop with done | ⟨r,qr,rl,user,old⟩
    · exact .inl done
    exact .inr ⟨r,by omega,rl,user,old⟩
  exact follow peers plan wait (.inr (.inr ⟨v,facts,ready,pick⟩)) jd dl cov next num tree stop

theorem parked (cuts : ImageCuts) (plan : RetryPlan)
    (park : ParkedCaller w e sig b i d x) (wait : Awaiting w e sig b j i ip x)
    (jd : j < d) (dl : d ≤ l) (cov : CoveredPrefix e sig b l)
    (next : ProcessView.Next run i j l) (num : regRax (checked j).cpu = 24)
    (tree : UserState.Tree (checked j).cpu.external i) :
    ReturnedFrame e sig b i j l := by
  have peers := PipeRetry.waitingScans cuts
  have boot := park.scan.boot
  have sim := ProcessBoundary.replay (sig := sig) boot
  have stop := next.stop
  unfold ProcessView.User at stop
  rw [sim.state cov] at stop
  rcases approach peers plan wait (approachParked park) jd dl cov next num tree stop with
    done | ⟨r,dr,rl,user,still⟩
  · exact done
  have away : ∀ v, r ≤ v → v < l → ¬ ProcessView.User checked v i := by
    intro v rv vl
    have miss := next.away v (by omega) vl
    unfold ProcessView.User at miss
    rw [sim.state (cov.mono (Nat.le_of_lt vl))] at miss
    exact miss
  refine peerVisits (P := Awaiting w e sig b j i ip) boot (sim.covered.mp cov) rl
    user stop away still (fun h src path ne => h.user src path ne) ?_
  intro t v rt tl ne visit pending
  obtain ⟨q,c,tq,ql,old,again⟩ := peers.visit boot cov next (by omega) tl ne visit pending
  rcases approach peers plan old again (by omega) ql cov next num tree stop with
    done | ⟨z,qz,zl,here,kept⟩
  · exact .inl done
  exact .inr ⟨z,by omega,zl,here,kept⟩

end Kernel.Proofs.Direct.ProcessWaitStatus
