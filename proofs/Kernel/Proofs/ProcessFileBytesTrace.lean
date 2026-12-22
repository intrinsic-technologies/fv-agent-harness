import Kernel.Proofs.ProcessFileBytesRows

namespace Kernel.Proofs.Direct.ProcessFileBytes
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {s r : TraceStates} {i j t pos : Nat} {p : Slot}
  {o : Files.Description} {u : Files.Inode}

theorem Stable.transfer (h : Stable s i j u pos) (eq : ∀ l ≤ j, s l = r l) :
    Stable r i j u pos := by
  intro l lo hi
  rw [← eq l hi,← eq j (Nat.le_refl _)]
  exact h l lo hi

variable [Kernel.Proofs.NetworkConfig]

theorem Hit.transfer (h : Hit s i t p o u pos) (eq : ∀ l ≤ t, s l = r l) :
    Hit r i t p o u pos := by
  have issue := eq i (Nat.le_of_lt h.applied.order)
  have stop := eq t (Nat.le_refl _)
  refine ⟨?_,?_,⟨h.applied.order,?_,?_,?_⟩,?_,?_,?_⟩
  · unfold Call Transport.entered
    rw [← issue,← eq (i+1) h.applied.order]
    exact h.entry
  · unfold nr
    rw [← issue]
    exact h.number
  · intro l lo hi
    rw [← eq l hi]
    exact h.applied.kernel l lo hi
  · rw [← stop]
    exact h.applied.pc
  · intro l lo hi
    rw [← eq l (Nat.le_of_lt hi)]
    exact h.applied.first l lo hi
  · rw [← stop]
    exact h.positive
  · rw [← issue]
    exact h.file
  · rw [← issue,← stop]
    exact h.covered

theorem Visit.transfer (h : Visit s i j) (le : i ≤ j) (eq : ∀ l ≤ j, s l = r l) :
    Visit r i j := by
  intro u pos present
  rw [← eq j (Nat.le_refl _)] at present
  rcases h u pos present with ⟨old,away⟩ | ⟨t,p,o,lt,hit,same,old⟩
  · refine .inl ⟨old.transfer eq,?_⟩
    intro t p o bound other
    exact away t p o bound (other.transfer fun l hi => (eq l (Nat.le_trans hi bound)).symm)
  refine .inr ⟨t,p,o,lt,hit.transfer (fun l hi => eq l (Nat.le_trans hi (Nat.le_of_lt lt))),
    ?_,old.transfer eq⟩
  rw [← eq i le,← eq j (Nat.le_refl _)]
  exact same

end Kernel.Proofs.Direct.ProcessFileBytes
