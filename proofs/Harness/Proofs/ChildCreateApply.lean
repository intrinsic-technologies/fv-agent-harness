import Harness.Proofs.ProcessDisclosureInputs
import Harness.Proofs.ProcessCut
import Kernel.Proofs.ChildCreateApply
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open Harness.Spec.Headline Harness.Spec.Headline.ResultIO
open Kernel.Spec.Guarantees Kernel.Proofs.Direct Kernel.Proofs.Direct.ChildCreate
open JobChannel.HTTPS.Agent

variable {r : KernelRun} {t : Nat} {first : Event} {row old : Row}

private theorem atResume (reply : PipeReply) (resume : PipeResume) (cov : r.Covered t)
    (visit : Visit r (userStart r t) (t - userStart r t) first)
    (pipe : PipeCall r first) (free : FreePair r first.issue) :
    ∃ q, Allocation (r.state first.issue) (r.state first.resume) q := by
  have hb : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have call : ProcessView.Call pin r.state 1 first.issue := by
    rw [pin_eq_pinned]
    exact visit.2.1
  have bound := (ProcessCut.start r t).1
  have le := visit.2.2.2
  exact allocated reply resume hb (cov.mono (show first.resume ≤ t by omega))
    call visit.2.2.1 pipe.1 pipe.2.1 free pipe.2.2

theorem allocate (reply : PipeReply) (resume : PipeResume) : AtCuts Allocate := by
  intro r ed run t cov first visit pipe free
  obtain ⟨q,h⟩ := atResume reply resume cov visit pipe free
  refine ⟨q,?_,h.copied,h.fresh,h.count,h.reader,h.writer⟩
  rw [Event.code,h.returned]
  rfl

end Harness.Proofs.ProcessDisclosure.Capture
