import Harness.Proofs.Guarantees.KernelClauses
import Harness.Proofs.ProcessCut
import Harness.Proofs.ProcessResultsCut
import Harness.Proofs.ProcessDisclosureOutcome
import Kernel.Proofs.ProcessPipeCallPipes
import Harness.Proofs.ProcessPinned

namespace Harness.Proofs.Headline

open Harness.Spec.Headline Harness.Spec.Runtime
open JobChannel.Controller (Edition)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ProcessResults
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (nr)
open Kernel.Proofs.Direct (pin pin_eq_pinned)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem closeResults (pipes : Kernel.Proofs.Direct.ProcessPipeCall.Pipes)
    (writes : ∀ (r : KernelRun) (ed : Edition), PinnedRun r ed →
      ∀ k n, FirstUser r.state k → r.Covered (k+n) →
      ∀ j, k ≤ j → j < k+n → ProcessView.Call large r.state 1 j →
        ProcessView.Endpoint r.state 1 j resultPipe true → nr r.state j = 1 ∨ nr r.state j = 3 →
        Published r k n j → nr r.state j = 1 ∧
          ∃ rows f o before xs, Offer r k j ResultIO.reply (ResultIO.Grounded r k n) rows f o before xs) :
    ProcessDisclosure.Results := by
  intro r ed run t cov
  obtain ⟨_,first | ⟨eq,_⟩⟩ := ProcessCut.start r t
  · have hb : Booted pin r.world r.env r.initial := by
      rw [pin_eq_pinned]
      exact r.boot
    have cut := ProcessCut.covered cov
    have receipt := pipes (sig := r.signals) hb first cut
    rw [pin_eq_pinned] at receipt
    obtain ⟨who,history,_⟩ := receipt
    exact results_of_writes pinned cut history (writes r ed run _ _ first cut)
  · rw [eq, Nat.sub_self]
    exact ProcessResults.before_user r t

end Harness.Proofs.Headline
