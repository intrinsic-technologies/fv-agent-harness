import Harness.Proofs.Guarantees.OnlineHistoryTakenSpec

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ServiceObservable.OnlineHistory

open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open JobChannel.HTTPS.Agent
open JobChannel (Bytes)

variable {r : KernelRun} {k n j l u : Nat} {who : Attribution} {xs : Bytes}

private abbrev requestPipe := Pipes.index _root_.JobChannel.Harness.Pipe.request

private theorem unchanged (le : j ≤ l)
    (none : ∀ t, j ≤ k+t → k+t < l → ∀ data, ¬ Commit r.state k (k+t) requestPipe false data) :
    Pipes.taken r k (l-k) .request = Pipes.taken r k (j-k) .request := by
  suffices ∀ d, j-k+d ≤ l-k →
      Pipes.taken r k (j-k+d) .request = Pipes.taken r k (j-k) .request by
    obtain ⟨d, eq⟩ := Nat.exists_eq_add_of_le (show j-k ≤ l-k by omega)
    rw [eq]
    exact this d (by omega)
  intro d
  induction d with
  | zero => exact fun _ => rfl
  | succ d ih =>
    intro bound
    have empty : Pipes.read r k (j-k+d) .request = [] := by
      apply Classical.byContradiction
      intro nonempty
      apply none (j-k+d) (by omega) (by omega) (Pipes.read r k (j-k+d) .request)
      exact ⟨Nat.le_add_right _ _, by
        rw [Nat.add_sub_cancel_left]
        exact Pipes.read_transfer.mpr ⟨nonempty,rfl⟩⟩
    rw [Nat.add_succ, Pipes.taken_next, empty, List.append_nil, ih (by omega)]

private theorem source (kernel : JobChannel.HTTPS.Agent.Kernel) (cov : r.Covered (k+n))
    (hist : PipeHistory who large r.state k (k+n)) (start : User r.state j 0)
    (lo : j ≤ k+u) (lt : u < n) (cm : Commit r.state k (k+u) requestPipe false xs) :
    ∃ a, j ≤ a ∧ a < k+u ∧ who (k+u) = (0,a) ∧
      Issuer large r.state k (k+u) requestPipe false xs 0 a := by
  obtain ⟨h, eq, prior, src⟩ := ProcessCore.commit_issuer
    (d := .request) (wr := false) kernel cov hist lt cm
  exact ⟨k+h, Nat.le_of_not_gt (fun old => src.waiting j old (by omega) start),
    Nat.add_lt_add_left prior k, eq, src⟩

theorem takenQuiet : TakenQuiet := by
  intro run first len fromTick stop actor kernel cov hist lo hi start other
  have eq := unchanged (r := run) (k := first) (Nat.add_le_add_left lo first)
    (fun t lower upper data cm => by
      obtain ⟨a, le, lt, _, src⟩ := source kernel cov hist start lower (by omega) cm
      have no := other a le (Nat.lt_trans lt upper) src.call
      exact src.operation.elim (fun h => no.1 h.1) no.2)
  rwa [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at eq

private theorem issued (kernel : JobChannel.HTTPS.Agent.Kernel) (cov : r.Covered (k+n))
    (hist : PipeHistory who large r.state k (k+n)) (next : Next r.state 0 j l) (hi : l ≤ k+n)
    (lo : j ≤ k+u) (lt : k+u < l) (cm : Commit r.state k (k+u) requestPipe false xs) :
    who (k+u) = (0,j) := by
  obtain ⟨a, le, prior, eq, src⟩ := source kernel cov hist next.start lo (by omega) cm
  rcases Nat.eq_or_lt_of_le le with rfl | later
  · exact eq
  · exact False.elim (next.away a later (Nat.lt_trans prior lt) ⟨src.call.1, src.call.2.1⟩)

theorem takenEmpty : TakenEmpty := by
  intro run first len issue stop actor kernel cov hist next hi none
  apply unchanged (Nat.le_of_lt next.order)
  intro u lo lt data cm
  exact none _ lt _ cm (issued kernel cov hist next hi lo lt cm)

theorem takenRead : TakenRead := by
  intro run first len issue stop t actor data kernel cov hist next hi nr0 jt tl cm id
  have kt := cm.1
  have unique : ∀ u, issue ≤ first+u → first+u < stop →
      ∀ bs, Commit run.state first (first+u) requestPipe false bs → t = first+u := by
    intro u lo lt bs read
    have same := issued kernel cov hist next hi lo lt read
    exact hist.once t (by omega) _ (by omega) requestPipe false data bs 0 issue cm read id same nr0
  have pre := unchanged (r := run) (k := first) (Nat.le_of_lt jt)
    (fun u lo lt bs h => (Nat.ne_of_lt lt) (unique u lo (by omega) bs h).symm)
  have post := unchanged (r := run) (k := first) (j := t+1) tl
    (fun u lo lt bs h => (Nat.ne_of_lt lo) (unique u (by omega) lt bs h))
  rw [post, show t+1-first = t-first+1 by omega, Pipes.taken_next,
    (Pipes.read_transfer.mp cm.2).2, pre]

end Harness.Proofs.ServiceObservable.OnlineHistory
