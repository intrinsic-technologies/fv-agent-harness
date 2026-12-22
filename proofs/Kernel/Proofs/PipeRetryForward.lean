import Kernel.Proofs.PipeRetryWaiting
import Kernel.Proofs.PipeRetryBody
import Kernel.Proofs.ProcessPipeCallHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessPipeCall ProcessSwitch
open SlotModel.Schedule (roundSlot)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a : PlatformState} {u : Option Slot} {ret ip : Addr}
  {idle flag wr : Bool} {first n d t j k l : Nat} {p : Rings.Pipe} {i : Slot}

theorem retryWaiting (endpoint : BlockedEndpoint) (lift : LiftPlan) (receipts : Receipts)
    (h : ParkHandler w e sig b u ret idle first n flag d x t a)
    (prev : ParkPrefix first n x.cpu.external)
    (wait : Awaiting w e sig b j (roundSlot first n) ip x)
    (jd : j < d) (tl : t ≤ l) (firstUser : FirstUser (traceWith e sig b) k)
    (cov : CoveredPrefix e sig b l)
    (next : Next (traceWith e sig b) (roundSlot first n) j l)
    (issue : ScalarIssue (traceWith e sig b) k (roundSlot first n) j p wr) :
    Finished (traceWith e sig b) k j d l (roundSlot first n) p wr ∨
      ∃ q c, d < q ∧ q ≤ l ∧ Awaiting w e sig b j (roundSlot first n) ip c ∧
        ScanEnd w e sig b u ret q c := by
  have dt := h.elapsed
  have gap : Away (traceWith e sig b) (roundSlot first n) j t :=
    fun z jz zt => next.away z jz (Nat.lt_of_lt_of_le zt tl)
  obtain ⟨_,num,args,identity⟩ := physicalArguments h jd wait.saved
  have small : nr (traceWith e sig b) j < 4 := by
    rw [issue.number]
    cases wr <;> decide
  obtain ⟨sel,boot⟩ := (endpoint h jd gap small wait.saved p wr).mp issue.endpoint
  have fd : a.cpu.GPR[6] = (traceWith e sig b j).cpu.GPR[7] := args.fd
  rw [← fd] at sel
  have sim := ProcessBoundary.replay (sig := sig) h.facts.boot
  have reads : Frame (UserState.Reads (roundSlot first n)) (traceWith e sig b j).cpu.external
      x.cpu.external := by
    rw [sim.state (cov.mono (show j ≤ l by omega))]
    exact wait.reads
  have original := retryEntry h jd args reads boot identity
  obtain ⟨j',P,m,jd',other,away,entry,pos,path,tick,partialRun⟩ :=
    planAtEntry lift receipts.attempts h firstUser cov tl (num.trans issue.number) sel boot
      ⟨j,jd,issue,gap,original⟩
  have same : j' = j := by
    rcases Nat.lt_trichotomy j' j with before | eq | later
    · exact (away j before (by omega) next.start).elim
    · exact eq
    exact (next.away j' later (by omega) ⟨other.call.1,other.call.2.1⟩).elim
  subst j'
  have user := (ProcessBoundary.visit h.facts.boot cov next.stop).2.user.cpu.ready.slot.user.cpl
  obtain ⟨r,y,long,rl,span,_,out,fr,result⟩ := byUser path
    (fun step => (tick _ _ _ _ step).1.1.kernel) h.facts.actual h.facts.covered tl user
  by_cases block : y.cpu.GPR[0] = kBlock
  · obtain ⟨q,c,rq,ql,_,again⟩ := wait.retryScan h prev out fr.blocked rl user
    rw [ite_eq_left block] at again
    exact .inr ⟨q,c,by omega,ql,again.2,again.1⟩
  obtain ⟨z,less,land,frames,_⟩ := wait.wakeChosen h prev out block (by omega) rl cov next
  have cr := (sim.state (cov.mono rl)).trans out.facts.actual
  have cl := (sim.state cov).trans land.actual
  have returned : AttemptReturn (traceWith e sig b) (roundSlot first n) r l := by
    refine ⟨rl,?_,?_⟩
    · rw [cl,cr]
      exact frames.reads _
    rw [cr]
    exact (land.registers sim next.order).2.1
  exact .inl ⟨t,r,by omega,by omega,less,by rw [cr]; exact block,entry,
    (partialRun r y (by omega) rl span).1,returned,(result rl).2 block next returned⟩

theorem afterPeerRetry (peers : WaitingScans)
    (entry : ParkEntry w e sig b u ret idle first n flag d x)
    (prev : ParkPrefix first n x.cpu.external) (ne : i ≠ roundSlot first n)
    (wait : Awaiting w e sig b j i ip x) (dl : d ≤ l)
    (user : (Checked.Execution.traceWith e sig b l).cpu.CPL = 3) :
    ∃ q c, d < q ∧ q ≤ l ∧ Awaiting w e sig b j i ip c ∧ ScanEnd w e sig b u ret q c := by
  obtain ⟨t,a,m,r,y,dt,tr,rl,h,out,_,read⟩ := peers.retry entry dl user
  obtain ⟨_,pos,plan⟩ := advancePeers h prev out
  obtain ⟨z,f,lo,hi,_,_,facts,hit,prior,kept,other⟩ := byUser plan
    (fun step => (step.checks (b := b) h.facts.boot.1).2.priv)
    out.facts.actual out.facts.covered rl user
  have old : Awaiting w e sig b j i ip f :=
    ⟨wait.saved.held ((retryPeerFrame (i := i) h out (.inr wait.saved.state)).trans (other i ne)).held,
      (wait.reads.trans (read i ne)).trans (kept.reads i)⟩
  obtain ⟨q,c,zq,ql,path,atScan,fr⟩ :=
    (scanAgain facts h.entry.lt prior hit).byUser facts.actual facts.covered hi user
  exact ⟨q,c,by omega,ql,old.scan h.facts.boot.1 path fr,atScan⟩

end Kernel.Proofs.Direct.PipeRetry
