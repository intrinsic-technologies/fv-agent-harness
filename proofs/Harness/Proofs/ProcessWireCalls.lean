import Kernel.Spec.Guarantees.ProcessView.Steps
import Harness.Proofs.ProcessWireReturn

namespace Harness.Proofs.ProcessWire
open Harness.Spec.Runtime Harness.Spec.Headline JobChannel.HTTPS.Agent
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Statement
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

variable {r : KernelRun} {j l d t : Nat}

theorem first_bell (frames : FramesFromService r t)
    (next : ProcessView.Next r.state 0 j l) (covered : l ≤ t)
    (lo : j < d) (hi : d < l) (bell : Tx.txDoorbellWrites (r.obs d) ≠ []) :
    (Tx.txDoorbellWrites (r.obs d)).length = 1 ∧
    Transport.request KernelLinkMap.pinned large r.state j d 34 ∧
    ∀ u, j ≤ u → u < d → Tx.txDoorbellWrites (r.obs u) = [] := by
  cases eq : Tx.txDoorbellWrites (r.obs d) with
  | nil => exact (bell eq).elim
  | cons e es =>
    have pub := (frames.2 d (Nat.lt_of_lt_of_le hi covered)).2 e
      (by rw [eq]; exact List.mem_cons_self)
    obtain ⟨one,_,_,_,_,_,_,i,req,_,first,_⟩ := pub
    have same : i = j := by
      rcases Nat.lt_trichotomy i j with before | same | after
      · have bad := next.start.1.symm.trans (req.2.2.2.2 j before (Nat.le_of_lt lo)).1
        contradiction
      · exact same
      · exact (next.away i after (Nat.lt_trans req.1 hi)
          ⟨req.2.1.1,req.2.1.2.1⟩).elim
    subst i
    exact ⟨by rw [← eq,one]; rfl,req,first⟩

theorem count_after_bell {cut : Nat} (frames : FramesFromService r t)
    (next : ProcessView.Next r.state 0 j l) (covered : l ≤ t)
    (lo : j < d) (hi : d < cut) (stop : cut ≤ l) (bell : Tx.txDoorbellWrites (r.obs d) ≠ []) :
    Tx.publishedCount r.obs cut = Tx.publishedCount r.obs d + 1 := by
  have len := (first_bell frames next covered lo (Nat.lt_of_lt_of_le hi stop) bell).1
  have keep : ∀ m, d+1 ≤ m → m ≤ l →
      Tx.publishedCount r.obs m = Tx.publishedCount r.obs d + 1 := by
    intro m lower
    induction lower with
    | refl =>
      intro _
      rw [pubSucc,len]
    | @step m bound ih =>
      intro h
      have quiet : Tx.txDoorbellWrites (r.obs m) = [] := by
        apply Classical.byContradiction
        intro written
        have prior := (first_bell (j := j) (l := l) (d := m) frames next covered
          (Nat.lt_trans lo bound) h written).2.2
        exact bell (prior d (Nat.le_of_lt lo) bound)
      rw [pubSucc,quiet,List.length_nil,Nat.add_zero]
      exact ih (Nat.le_of_lt h)
  exact keep cut hi stop

end Harness.Proofs.ProcessWire
