import Harness.Proofs.Guarantees.FileHistorySpec
import Kernel.Proofs.FileHistorySpec
import Kernel.Proofs.ProcessOutside

namespace Harness.Proofs.Headline

open Harness.Spec.Headline Harness.Spec.Runtime JobChannel.HTTPS.Agent
open Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.FileHistory (AtCuts)
open Kernel.Proofs.Direct.ProcessFiles (OutsideUpdates)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem fileEvidence (history : AtCuts) (updates : OutsideUpdates)
    {r : KernelRun} {t : Nat} (cov : r.Covered t) : FileEvidence r t := by
  have pin : Kernel.Proofs.Direct.pin = large := Kernel.Proofs.Direct.pin_eq_pinned
  have hb : Booted Kernel.Proofs.Direct.pin r.world r.env r.initial := by
    rw [pin]
    exact r.boot
  constructor
  · intro k n first stop
    subst t
    have trace := history r.world r.env r.signals r.initial hb k n first cov
    rw [pin] at trace
    exact trace
  · exact updates (sig := r.signals) hb cov

theorem fileEvidenceAtCuts (history : AtCuts) (updates : OutsideUpdates) :
    FileEvidenceAtCuts :=
  fun _ _ _ _ cov => fileEvidence history updates cov

end Harness.Proofs.Headline
