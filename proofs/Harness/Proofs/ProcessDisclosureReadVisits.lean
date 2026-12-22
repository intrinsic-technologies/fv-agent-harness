import Harness.Proofs.ProcessDisclosureWorkerBody
import Harness.Proofs.ProcessDisclosureResume

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Checked.Execution (traceWith)
open Kernel.Proofs.Direct
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp)
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open Harness.Spec.Headline.ResultIO
open JobChannel.HTTPS.Agent

variable {r : KernelRun} {e : Event} {row : Row} {k n : Nat} {ip : Addr}

variable (pair : ∀ {p t l sp ret a}, ReadReady r p t sp ret →
    Booted pin r.world r.env r.initial → r.Covered l → t < l → (r.state l).cpu.CPL = 3 →
    traceWith r.env r.signals r.initial t = a → restricted r.world a.cpu.external →
    ∃ v, v < l ∧ ReadRun r p t v sp ret ∧ SingleRead r p t v ∧ WorkerBody r t v sp ret a)
  (retain : ∀ {owner ret idle first idx flag d x t a j},
    RunGuardCold.ParkHandler r.world r.env r.signals r.initial owner ret idle first idx flag d x t a →
    j < d → BlockFrame.Pending r.state (roundSlot first idx) j t →
      BlockFrame.Same r.state (roundSlot first idx) j t)
include pair retain

theorem workerAgain
    (boot : Booted pin r.world r.env r.initial) (cov : r.Covered e.resume)
    (visit : Visit r k n e) (read : PipeRead r row e) :
    OnRetry r.world r.env r.signals r.initial e.issue 1 ip
      (traceWith r.env r.signals r.initial e.issue).cpu.GPR[0] e.resume
      (∃ u v sp ret, ReadLanding r row e u v sp ret ∧ SingleRead r row u v) := by
  intro owner ret idle first idx flag d x t a jd tl slot saved h prev
  have pending : BlockFrame.Pending r.state 1 e.issue e.resume := by
    apply pendingAtReturn (r := r) cov visit.2.2.1
    have zero : ProcessView.nr r.state e.issue = 0 := read.1
    rw [zero]
    decide
  have part : BlockFrame.Pending r.state (roundSlot first idx) e.issue t := by
    rw [← slot]
    exact pending.prior (Nat.le_of_lt tl)
  have same : BlockFrame.Same r.state (roundSlot first idx) e.issue t :=
    retain h jd part
  rw [← slot] at same
  have old : ProcessSwitch.SavedIssue r.world r.env r.signals r.initial e.issue
      (roundSlot first idx) ip (traceWith r.env r.signals r.initial e.issue).cpu.GPR[0] 2 x := by
    rw [← slot]
    exact saved
  obtain ⟨entry,_⟩ := workerRetry cov read old h slot.symm jd tl same
  obtain ⟨v,vl,run,one,body⟩ := pair entry.ready boot cov tl visit.2.2.1.stop.1
    h.facts.actual h.facts.available
  have sim := ProcessBoundary.replay (sig := r.signals) boot
  have issued : r.state e.issue = traceWith r.env r.signals r.initial e.issue :=
    sim.state (cov.mono (Nat.le_of_lt visit.2.2.1.order))
  have nr : (r.state e.issue).cpu.GPR[0].toNat = 0 := read.1
  rw [issued] at nr
  have zero : procWord (roundSlot first idx) x.cpu.external 14 = 0 :=
    (ProcessPipeCall.retryArguments old h).2.1.trans (BitVec.eq_of_toNat_eq nr)
  have out : RunGuardCold.ParkReturn r.world r.env r.signals r.initial owner ret idle flag
      (procWord (roundSlot first idx) x.cpu.external 14) t a 1 v (r.state v) := by
    rw [zero]
    exact workerCallback h run body
  by_cases block : (r.state v).cpu.GPR[0] = kBlock
  · exact .inr ⟨1,v,r.state v,run.order,Nat.le_of_lt vl,out,block⟩
  have delivered := workerWake cov visit.2.2.1 old h prev slot
    (Nat.lt_trans entry.issue run.order) vl out block
  exact .inl ⟨t,v,_,_,entry.land boot cov visit run vl delivered,one⟩

theorem readVisitsOfSchedules
    (returns : ProcessSwitch.AnswerReturns r.world r.env r.signals r.initial)
    (cov : r.Covered (k+n)) : ReadVisits r k n := by
  intro row e visit read _
  have bound := cov.mono visit.2.2.2
  have next := visit.2.2.1
  obtain ⟨ent,len,ip,u,call,arrived,_,entry,_⟩ := workerFresh bound visit read
  have mem : restricted r.world (traceWith r.env r.signals r.initial u).cpu.external := by
    obtain ⟨_,_,_,_,_,_,_,_,_,ok,_⟩ := arrived
    exact ok
  have boot := ent.here.boot
  obtain ⟨v,vl,run,one,body⟩ := pair entry.ready boot bound entry.bound next.stop.1
    rfl mem
  have rp := body.reply ent call arrived run
  have sim := ProcessBoundary.replay (sig := r.signals) boot
  have atV : traceWith r.env r.signals r.initial v = r.state v :=
    (sim.state (bound.mono (Nat.le_of_lt vl))).symm
  have before := Nat.lt_trans entry.issue run.order
  by_cases block : (r.state v).cpu.GPR[0] = kBlock
  · have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
    have atJ : r.state e.issue = traceWith r.env r.signals r.initial e.issue :=
      sim.state (bound.mono (Nat.le_of_lt next.order))
    have nr : (r.state e.issue).cpu.GPR[0].toNat = 0 := read.1
    rw [atJ] at nr
    have zero : (traceWith r.env r.signals r.initial e.issue).cpu.GPR[0] = 0 :=
      BitVec.eq_of_toNat_eq nr
    have eligible : Assembly.Slice.RetryNumber
        (traceWith r.env r.signals r.initial e.issue).cpu.GPR[0] := by
      rw [zero]
      unfold Assembly.Slice.RetryNumber
      decide
    have long : e.issue + 1 + 1 ≤ v := by
      have start := entry.issue
      have elapsed := run.order
      omega
    have ready := rp.blocked ent.here ent.src chk call (by decide : 0 < 1) long eligible block
    have user := next.stop.1
    have last : r.state e.resume = traceWith r.env r.signals r.initial e.resume :=
      sim.state bound
    rw [last] at user
    obtain ⟨m,x,lo,hi,_,_,park,saved,_⟩ := ProcessSwitch.byUser
      (ProcessSwitch.blockTrace call.start rp ready) (fun s => s.raw.kernel.priv.1)
      atV (sim.covered.mp (bound.mono (Nat.le_of_lt vl))) (Nat.le_of_lt vl) user
    exact resumeWorker saved park (by omega) hi bound next
      (workerAgain (ip := ip) pair retain boot bound visit read)
  have delivered := savedWorkerAnswer (r := r) (e := e) returns bound next ent call
    before vl atV rp block
  exact ⟨u,v,_,_,entry.land boot bound visit run vl delivered,one⟩

end Harness.Proofs.ProcessDisclosure.Capture
