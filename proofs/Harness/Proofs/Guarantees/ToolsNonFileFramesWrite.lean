import Harness.Proofs.ProcessPinned
import Kernel.Proofs.ProcessSwitchAnswerReturns
import Kernel.Proofs.PipeRetryPeers
import Kernel.Proofs.PipeRetryEntry
import Kernel.Proofs.ProcessPipeCallReadExit
import Kernel.Proofs.ProcessPipeUnselectedPlan
import Kernel.Proofs.ProcessPipeFreshProof
import Kernel.Proofs.ProcessPipeFreshReceipt

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessWorkspace.StartView.Pipeout
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Proofs.Direct
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot)
open Kernel.Proofs.Direct.ProcessPipeCall
open Kernel.Proofs.Direct.ProcessSwitch
open Kernel.Proofs.Direct.PipeRetry (Awaiting WaitingScans)
open Kernel.Proofs.Direct.RunGuardCold (ParkHandler ParkPrefix ParkedCaller)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b x : PlatformState} {i : Fin 16} {u : Option (Fin 16)}
  {j l d t first n : Nat} {ret ip : Addr} {idle flag : Bool}

local notation "run" => traceWith e sig b

private abbrev WriteFrame (s : TraceStates) (i : Fin 16) (j l : Nat) :=
  ProcessView.Unchanged i (s j) (s l)

private theorem retry (h : ParkHandler w e sig b u ret idle first n flag d x t a)
    (prev : ParkPrefix first n x.cpu.external)
    (wait : Awaiting w e sig b j (roundSlot first n) ip x)
    (jd : j < d) (tl : t ≤ l) (cov : CoveredPrefix e sig b l)
    (next : ProcessView.Next run (roundSlot first n) j l) (nr : ProcessView.nr run j = 1) :
    WriteFrame run (roundSlot first n) j l ∨
      ∃ q z, d < q ∧ q ≤ l ∧ Awaiting w e sig b j (roundSlot first n) ip z ∧
        ScanEnd w e sig b u ret q z := by
  have boot := h.facts.boot
  have sim := ProcessBoundary.replay (sig := sig) boot
  have elapsed := h.elapsed
  have user := (ProcessBoundary.visit boot cov next.stop).2.user.cpu.ready.slot.user.cpl
  obtain ⟨_,num,_⟩ := PipeRetry.physicalArguments h jd wait.saved
  have one : procWord (roundSlot first n) x.cpu.external 14 = 1 :=
    BitVec.eq_of_toNat_eq (num.trans nr)
  obtain ⟨_,src⟩ := SlotModel.SysTransition.ParkHandler.writeEntry h one
  obtain ⟨cost,pos,body⟩ := writeParkFrames h one
  obtain ⟨r,y,long,rl,_,_,post,_,_,_,res⟩ := byUser body
    (fun edge => edge.2.1.1.1.kernel) h.facts.actual h.facts.covered tl user
  have back : RunGuardCold.ParkReturn w e sig b u ret idle flag
      (procWord (roundSlot first n) x.cpu.external 14) t a cost r y := by
    rw [one]
    exact post
  have reads := writeFrame boot.1 src res (roundSlot first n)
  by_cases block : y.cpu.GPR[0] = kBlock
  · obtain ⟨q,z,rq,ql,_,again⟩ := wait.retryScan h prev back (fun _ => reads) rl user
    rw [ite_eq_left block] at again
    exact .inr ⟨q,z,by omega,ql,again.2,again.1⟩
  obtain ⟨z,_,land,frames,_⟩ := wait.wakeChosen h prev back block (by omega) rl cov next
  have tree := (ProcessBoundary.ready boot (cov.mono (Nat.le_of_lt next.order))
    next.start).slot.image.slots (roundSlot first n)
  refine .inl (unchangedOfReads tree ?_)
  rw [sim.state (cov.mono (Nat.le_of_lt next.order)),sim.state cov,land.actual]
  exact ((wait.dispatch h).reads.trans reads).trans (frames.reads _)

private theorem scan (peers : WaitingScans) (wait : Awaiting w e sig b j i ip x)
    (atScan : ScanEnd w e sig b u ret d x) (jd : j < d) (dl : d ≤ l)
    (cov : CoveredPrefix e sig b l) (next : ProcessView.Next run i j l)
    (nr : ProcessView.nr run j = 1)
    (stop : ProcessView.User (Kernel.Proofs.Checked.Execution.traceWith e sig b) l i) :
    WriteFrame run i j l ∨ PeerVisit e sig b (Awaiting w e sig b j i ip) d l := by
  suffices ∀ fuel : Nat, l < d + fuel →
      WriteFrame run i j l ∨ PeerVisit e sig b (Awaiting w e sig b j i ip) d l from
    this (l+1) (by omega)
  intro fuel
  induction fuel generalizing d x u ret with
  | zero => omega
  | succ fuel ih =>
    intro bound
    have more {q z u ret} (dq : d < q) (ql : q ≤ l) (old : Awaiting w e sig b j i ip z)
        (hit : ScanEnd w e sig b u ret q z) :
        WriteFrame run i j l ∨ PeerVisit e sig b (Awaiting w e sig b j i ip) d l := by
      rcases ih old hit (by omega) ql (by omega) with done | ⟨v,qv,vl,user,still⟩
      · exact .inl done
      exact .inr ⟨v,by omega,vl,user,still⟩
    rcases atScan with idle | ⟨idle,idx,n,flag,entry,prev⟩ | ⟨v,facts,word,pick⟩
    · obtain ⟨q,z,dq,ql,path,hit,fr⟩ := (scanIdle idle).byUser idle.actual idle.covered dl stop.1
      exact more dq ql (wait.scan idle.boot.1 path fr) hit
    · by_cases same : i = roundSlot idx n
      · subst i
        obtain ⟨_,_,dispatch⟩ := entry.handler
        obtain ⟨t,a,_,tl,_,_,_,h⟩ := byUser dispatch (fun step => step.1.kernel)
          entry.facts.actual entry.facts.covered dl stop.1
        rcases retry h prev wait jd tl cov next nr with done | ⟨q,z,dq,ql,old,hit⟩
        · exact .inl done
        exact more dq ql old hit
      obtain ⟨q,z,dq,ql,old,hit⟩ := PipeRetry.afterPeerRetry peers entry prev same wait dl stop.1
      exact more dq ql old hit
    have ne : i ≠ v := by
      intro eq
      subst v
      exact absurd (wait.saved.state.symm.trans word) (by decide)
    rcases peers.step wait stop dl ne facts pick word with visit | ⟨q,z,dq,ql,old,again,round⟩
    · exact .inr visit
    have park := again.parkFacts (fun _ no => nomatch no)
    obtain ⟨m,y,qm,ml,path,hit,fr⟩ := (scanRound park round).byUser
      again.actual again.covered (Nat.le_of_lt ql) stop.1
    exact more (by omega) ml (old.scan park.boot.1 path fr) hit

private theorem approach (peers : WaitingScans) (wait : Awaiting w e sig b j i ip x)
    (app : Approach w e sig b d x) (jd : j < d) (dl : d ≤ l)
    (cov : CoveredPrefix e sig b l) (next : ProcessView.Next run i j l)
    (nr : ProcessView.nr run j = 1)
    (stop : ProcessView.User (Kernel.Proofs.Checked.Execution.traceWith e sig b) l i) :
    WriteFrame run i j l ∨ PeerVisit e sig b (Awaiting w e sig b j i ip) d l := by
  obtain ⟨u,ret,facts,again | ⟨v,word,pick⟩⟩ := app
  · obtain ⟨q,z,dq,ql,path,hit,fr⟩ := again.byUser facts.actual facts.covered dl stop.1
    rcases scan peers (wait.scan facts.boot.1 path fr) hit (by omega) ql cov next nr stop
        with done | ⟨p,qp,pl,user,old⟩
    · exact .inl done
    exact .inr ⟨p,by omega,pl,user,old⟩
  exact scan peers wait (.inr (.inr ⟨v,facts,word,pick⟩)) jd dl cov next nr stop

private theorem parked (peers : WaitingScans) (park : ParkedCaller w e sig b i d x)
    (wait : Awaiting w e sig b j i ip x) (jd : j < d) (dl : d ≤ l)
    (cov : CoveredPrefix e sig b l) (next : ProcessView.Next run i j l)
    (nr : ProcessView.nr run j = 1) : WriteFrame run i j l := by
  have boot := park.scan.boot
  have sim := ProcessBoundary.replay (sig := sig) boot
  have stop := next.stop
  unfold ProcessView.User at stop
  rw [sim.state cov] at stop
  rcases approach peers wait (approachParked park) jd dl cov next nr stop with
      done | ⟨p,dp,pl,user,old⟩
  · exact done
  refine peerVisits (P := Awaiting w e sig b j i ip) boot (sim.covered.mp cov)
    pl user stop ?_ old (fun h src path ne => h.user src path ne) ?_
  · intro v pv vl
    have away := next.away v (by omega) vl
    unfold ProcessView.User at away
    rw [sim.state (cov.mono (Nat.le_of_lt vl))] at away
    exact away
  intro t v pt tl ne visit pending
  obtain ⟨q,z,tq,ql,held,app⟩ := peers.visit boot cov next (by omega) tl ne visit pending
  rcases approach peers held app (by omega) ql cov next nr stop with done | ⟨m,qm,ml,here,kept⟩
  · exact .inl done
  exact .inr ⟨m,by omega,ml,here,kept⟩

theorem writeAtNext (cuts : ImageCuts) (boot : Booted pin w e b)
    (cov : CoveredPrefix e sig b l) (next : ProcessView.Next run i j l)
    (call : ProcessView.Call pin run i j) (nr : ProcessView.nr run j = 1) :
    ProcessView.Unchanged i (run j) (run l) := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  have atJ := sim.state (cov.mono (Nat.le_of_lt next.order))
  have num : (regRax (Kernel.Proofs.Checked.Execution.traceWith e sig b j).cpu).toNat =
      ProcessView.scalar true := by
    unfold ProcessView.nr at nr
    rw [atJ] at nr
    exact nr
  obtain ⟨entry,_,ip,issued⟩ := ProcessBoundary.issued boot (cov.mono next.order) call
  rcases freshDispatch sim cov issued next.order num with ⟨t,jt,tl,_,route⟩ | pending
  case inr => exact (pending.1 next.stop.1).elim
  have input := route.input entry issued num
  obtain ⟨cost,pos,body⟩ := scalarPlan (i := i) (wr := true) (sp := freshStack true)
    (ret := 0x200cae) boot.2.1 sim (cov.mono tl) rfl input.ready input.seg input.code input.source
  have check : ∀ v a c o, ScalarEdge w e sig (run t) i true v a c o →
      CodeCheck (fun _ => False) (handlerStores w i true) w e sig
        (TameKcR (i ≠ 0) (NonRow PhysKeep) e sig) v a c o :=
    fun _ _ _ _ edge => CodeCheck.dropRx edge.1
  have paired := freshPair (wr := true) (@SlotModel.SysTransition.PipeEffects.pairedRows _)
    route entry body check
  rcases freshUntil sim cov tl rfl paired (fun step => (check _ _ _ _ step.1).control.1.priv.1)
      with ⟨r,lo,rl,path,out⟩ | pending
  case inr => exact (pending.1 next.stop.1).elim
  obtain ⟨reply,blocked⟩ := freshFinish route entry issued num check path out
  rcases freshTail sim entry issued cov (freshEligible num) reply (by omega) rl blocked with
      ⟨d,x,rd,dl,_,result⟩ | pending
  case inr => exact (pending.1 next.stop.1).elim
  rcases result with ⟨_,park,wait,_⟩ | ⟨_,ready,wait⟩
  · exact parked (PipeRetry.waitingScans cuts) park wait (by omega) dl cov next nr
  have returned := freshAttemptReturn cuts.answerReturns wait ready (by omega) rd dl cov next
  have tree := (ProcessBoundary.ready boot (cov.mono (Nat.le_of_lt next.order))
    next.start).slot.image.slots i
  have source := input.source
  simp only [ite_true] at source
  have fr := writeFrame boot.1 source out.1 i
  refine unchangedOfReads tree ?_
  rw [atJ]
  exact ((route.reads entry issued i).trans fr).trans returned.post

end Harness.Proofs.ProcessWorkspace.StartView.Pipeout
