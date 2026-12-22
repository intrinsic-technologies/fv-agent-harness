import Harness.Proofs.Guarantees.OnlineHistorySentSpec

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ServiceObservable.OnlineHistory

open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open JobChannel.HTTPS.Agent

theorem sentQuiet : SentQuiet := by
  intro run k n i l who kernel cov hist lo hi start other
  have empty : ∀ t, i ≤ t → t < l → Pipes.written run k t .reply = [] := by
    intro t le lt
    apply Classical.byContradiction
    intro ne
    have cm : Commit run.state k (k+t) (Pipes.index .reply) true
        (Pipes.written run k t .reply) := by
      refine ⟨Nat.le_add_right _ _, ?_⟩
      rw [Nat.add_sub_cancel_left]
      exact Pipes.written_transfer.mpr ⟨ne, rfl⟩
    obtain ⟨h, _, prior, src⟩ := ProcessCore.commit_issuer
      (d := .reply) (wr := true) kernel cov hist (Nat.lt_of_lt_of_le lt hi) cm
    have beginAt : k+i ≤ k+h :=
      Nat.le_of_not_gt (fun old => src.waiting (k+i) old (by omega) start)
    have no := other (k+h) beginAt (by omega) src.call
    exact src.operation.elim (fun h => no.1 h.1) no.2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le lo
  clear lo hi other
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ, Pipes.sent_next, empty _ (by omega) (by omega), List.append_nil]
    exact ih (fun t le lt => empty t le (by omega))

end Harness.Proofs.ServiceObservable.OnlineHistory
