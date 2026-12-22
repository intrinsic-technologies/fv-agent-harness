import Harness.Proofs.ProcessDisclosureCapture

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open Harness.Spec.Headline Harness.Spec.Headline.ResultIO
open Kernel.Spec.Guarantees
open JobChannel.Harness JobChannel.HTTPS.Agent

attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k n : Nat} {row : Row} {first fork shut close e : Event}
    {es : List Event}

theorem Visits.ordered (all : Visits r k n es) :
    es.Pairwise (fun e f => e.resume ≤ f.issue) := by
  obtain ⟨_,_,_,_,_,calls⟩ := all
  exact (List.pairwise_append.mp calls.1).1

theorem Visits.visit (all : Visits r k n es) (mem : e ∈ es) : Visit r k n e := by
  obtain ⟨_,_,_,_,hi,calls⟩ := all
  obtain ⟨⟨lo,_,_,entry⟩,next,le⟩ := calls.2.1 e (List.mem_append_left _ mem)
  exact ⟨lo,entry,next,Nat.le_trans le hi⟩

theorem Window.order (win : Window r k n row first fork shut es close) :
    first.resume ≤ fork.issue ∧ fork.resume ≤ shut.issue ∧ shut.resume ≤ close.issue ∧
    es.Pairwise (fun e f => e.resume ≤ f.issue) ∧
    ∀ x ∈ es, shut.resume ≤ x.issue ∧ x.resume ≤ close.issue := by
  obtain ⟨a,rest⟩ := List.pairwise_cons.mp win.visits.ordered
  obtain ⟨b,rest⟩ := List.pairwise_cons.mp rest
  obtain ⟨c,rest⟩ := List.pairwise_cons.mp rest
  obtain ⟨ordered,_,earlier⟩ := List.pairwise_append.mp rest
  exact ⟨a fork (.head _),b shut (.head _),c close (by simp),ordered,
    fun x mem => ⟨c x (List.mem_append_left _ mem),earlier x mem close (.head _)⟩⟩

theorem Window.within (win : Window r k n row first fork shut es close) :
    first.resume ≤ close.issue ∧
    ∀ x ∈ es, first.resume ≤ x.issue ∧ x.issue < x.resume ∧ x.resume ≤ close.issue := by
  have before := (List.pairwise_cons.mp win.visits.ordered).1
  refine ⟨before close (by simp),?_⟩
  intro x mem
  have inReads := List.mem_append_left [close] mem
  have visit := win.visits.visit (.tail _ (.tail _ (.tail _ inReads)))
  exact ⟨before x (.tail _ (.tail _ inReads)),visit.2.2.1.order,
    (win.order.2.2.2.2 x mem).2⟩

end Harness.Proofs.ProcessDisclosure.Capture
