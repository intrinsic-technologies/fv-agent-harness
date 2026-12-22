import Harness.Proofs.ProcessCut
import Harness.Proofs.ProcessScrubTrace
import Harness.Proofs.ProcessServiceCallsAdvance
import Harness.Proofs.ProcessServiceCallsAssemblySpec
import Kernel.Proofs.ProcessPendingNmi

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessScrub
open Harness.Spec.Headline Harness.Spec.ServiceSecurity
open Harness.Spec.Runtime (large)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (User Call)
open Kernel.Proofs.Direct.ProcessBoundary (Fault)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

theorem Observed.faultFrame (trace : Observed) (kernel : JobChannel.HTTPS.Agent.Kernel)
    (views : ServiceTrace.ViewAtTlsCut) (forms : ServiceForms) :
    AtVisits fun r k t =>
      ∀ i, k ≤ i → i < t → User r.state i 0 → ¬ User r.state (i+1) 0 →
        ¬ Call large r.state 0 i → Fault r.world r.env r.signals r.initial i 0 →
        SlotFrame r i := by
  intro r ed pinned k t first kt cov lib i ki it start left missed fault
  have source := trace.departure r ed pinned k t first kt cov lib i (i+1) ki
    (Nat.lt_succ_self _) it start left missed
  rcases source with ⟨s,pre,code⟩ | frame
  · have eq : k = userStart r t := by
      rcases (ProcessCut.start r t).2 with found | ⟨_,none⟩
      · exact first.unique found
      · exact (none k kt first.1).elim
    have p : Horizon r k t := ⟨kernel,cov,eq⟩
    have view : ViewAt r k t := by
      rw [eq]
      exact views pinned cov (eq ▸ first) lib
    have retry : ServiceTrace.Retry r s i := fun _ => ⟨pre,missed,left,code⟩
    have event := retry.nmi p view (forms p view) ki it start
    have blocked := (Kernel.Proofs.Direct.ProcessBoundary.pendingNmi (bootPin r)
      (cov.mono it) start event pre.clear.movss pre.clear.singleStep).2
    have sim := Kernel.Proofs.Direct.ProcessBoundary.replay (sig := r.signals) (bootPin r)
    rw [sim.state (cov.mono it)] at blocked
    exact (Bool.false_ne_true (fault.2.trap.free.symm.trans blocked)).elim
  · exact frame

end Harness.Proofs.ProcessScrub
