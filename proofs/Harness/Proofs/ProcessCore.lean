import Harness.Proofs.ProcessCoreContact
import Harness.Proofs.ProcessCoreVisits

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ProcessCore
open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Execution
open _root_.JobChannel.Harness (Pipe)
variable {r : KernelRun} {k n : Nat} {ed : Controller.Edition}

theorem streams_before_calls (kernel : Kernel) (first : FirstUser r.state k)
    (cov : r.Covered (k+n)) (view : CoreView r k n)
    (none : ∀ i < n, ¬ Call large r.state 2 (k+i)) (d : Pipe) :
    Core.stream r k n d = [] := by
  obtain ⟨_,hist,_⟩ := view.pipes
  have ok := view.checked kernel first
  have gap := quiet kernel cov ok hist (.inl rfl) (Nat.zero_le n) (Nat.le_refl n)
    (fun u _ => none u)
  rw [Core.split (Nat.zero_le n), ok.core_eq (Nat.le_refl n), gap.empty, List.append_nil]
  cases d <;> rfl

theorem emits_before_calls (kernel : Kernel) (first : FirstUser r.state k)
    (cov : r.Covered (k+n)) (view : CoreView r k n)
    (none : ∀ i < n, ¬ Call large r.state 2 (k+i)) :
    Core.Emits r k n (Controller.owner ed) := by
  have req : Pipes.sent r k n .request = [] := streams_before_calls kernel first cov view none .request
  have cmd : Pipes.sent r k n .command = [] := streams_before_calls kernel first cov view none .command
  constructor
  · rw [req]; exact List.nil_prefix
  · rw [cmd]; exact List.nil_prefix

end JobChannel.HTTPS.Agent.ProcessCore
