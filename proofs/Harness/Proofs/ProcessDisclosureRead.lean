import Harness.Proofs.ProcessDisclosureRing

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open Harness.Spec.Headline.ResultIO
open Kernel.Spec.Guarantees.ProcessView (BytesAt Next)
open Kernel.Spec.PageTable
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent

attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {row : Row} {start stop lo hi t : Nat} {e : Event}

structure ReadEffect (r : KernelRun) (row : Row) (start : Nat) (e : Event) : Prop where
  order : start ≤ e.issue
  visit : Next r.state 1 e.issue e.resume
  only : ∀ t, e.issue ≤ t → t < e.resume → popped r row start t ≠ [] →
    0 < e.code r ∧ e.issue < t ∧
    ∀ u, e.issue ≤ u → u < e.resume → popped r row start u ≠ [] → t = u
  copy : 0 < e.code r → ∃ t, e.issue < t ∧ t < e.resume ∧
    BytesAt (r.state e.resume) 1 (e.buf r) (popped r row start t) ∧
    e.code r = (popped r row start t).length ∧ (popped r row start t).length ≤ 4096

theorem positive (read : ReadEffect r row start e) (pos : 0 < e.code r) :
    ∃ data, BytesAt (r.state e.resume) 1 (e.buf r) data ∧
      e.code r = data.length ∧ data.length ≤ 4096 := by
  obtain ⟨t,_,_,copy⟩ := read.copy pos
  exact ⟨popped r row start t,copy⟩

end Harness.Proofs.ProcessDisclosure.Capture
