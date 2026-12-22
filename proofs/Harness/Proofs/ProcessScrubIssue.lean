import Harness.Proofs.ProcessScrubPhysicalSpec
import Harness.Proofs.ProcessTlsEntrySpEdges
import Harness.Proofs.ProcessServiceCallsOutput
import Harness.Proofs.LibFieldsDestSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessScrub
open Harness.Spec.Headline
open Harness.Spec.Runtime (large)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees.ProcessView (User Call nr)
attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k t j : Nat} {s : Slot.CPU}

theorem Step.suspended (away : User r.state j 0 → ¬ User r.state (j+1) 0)
    (issue : ServiceTrace.Issue r j) (exited : Call large r.state 0 j → nr r.state j = 25 →
      ∀ l, j < l → l ≤ t → ¬ User r.state l 0)
    (_heap : LibFields.HeapIssue r j) (departure : Departure r k j) : Regular r k t j := by
  have absent (left : serviceUser r j = true) (right : serviceUser r (j+1) = true) : False :=
    away (ServiceObservable.serviceUser_iff.mp left) (ServiceObservable.serviceUser_iff.mp right)
  have none {off} (h : serviceArrival r j off = true) : False := by
    obtain ⟨before,after,_⟩ := ServiceObservable.arrival_iff.mp h
    exact absent before after
  refine ⟨⟨⟨fun call => .inl (issue call).1,exited,?_,fun l u => (absent l u).elim,
    fun post => (none post).elim⟩,departure⟩,
    fun erase => (none erase).elim⟩
  intro call
  obtain ⟨a,b,ok⟩ := (issue call).2
  exact ⟨a,b,fun n => ⟨(ok.1 n).1,(ok.1 n).2.1⟩,
    fun n => ⟨(ok.2.1 n).1,(ok.2.1 n).2.1⟩,
    fun n => ⟨(ok.2.2 n).1,(ok.2.2 n).2.1⟩⟩

theorem Step.ofIssue (issue : ServiceTrace.Issue r j)
    (call : Call large r.state 0 j) (ne : nr r.state j ≠ 25)
    (heap : LibFields.HeapIssue r j) : Regular r k t j := by
  refine Step.suspended ?_ issue (fun _ eq => (ne eq).elim) heap
    (fun _ _ miss => (miss call).elim)
  intro _ next
  have user := next.1
  rw [call.2.2.1] at user
  contradiction

theorem Step.gap (away : User r.state j 0 → ¬ User r.state (j+1) 0)
    (miss : ¬ Call large r.state 0 j) (departure : Departure r k j) : Regular r k t j :=
  Step.suspended away (fun call => (miss call).elim) (fun call => (miss call).elim)
    (fun call => (miss call).elim) departure

theorem Step.retry (hit : ServiceTrace.Retry r s j) : Regular r k t j :=
  Step.gap (fun user => (hit user).2.2.1)
    (fun call => (hit ⟨call.1,call.2.1⟩).2.1 call)
    (fun user _ _ => .inl ⟨s,(hit user).1,(hit user).2.2.2⟩)

end Harness.Proofs.ProcessScrub
