import Kernel.Proofs.PrefixPlanLoop

namespace Kernel.Proofs.Direct.Resume
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {e : PlatformEnv} {sig : SignalSchedule} {P : Check} {R : Post}
variable {i k : Nat} {b b₀ : PlatformState}

namespace PrefixPlan

theorem traceBound (h : PrefixPlan e sig P i b R)
    (atI : traceWith e sig b₀ i = b) (cov : CoveredPrefix e sig b₀ i) (le : i ≤ k) :
    ∃ j, i ≤ j ∧ j ≤ k ∧ (j = k ∨ R j (traceWith e sig b₀ j)) ∧
      CoveredPrefix e sig b₀ j ∧ Span e sig P i b j (traceWith e sig b₀ j) ∧
      ∀ l, i ≤ l → l < j →
        Edge e sig l (traceWith e sig b₀ l) (traceWith e sig b₀ (l+1)) (obsWith e sig b₀ l) ∧
        P l (traceWith e sig b₀ l) (traceWith e sig b₀ (l+1)) (obsWith e sig b₀ l) := by
  have endpoint : ∃ j c, Span e sig P i b j c ∧ j ≤ k ∧ (j = k ∨ R j c) := by
    rcases h k le with ⟨j,c,path,hi,result⟩ | ⟨y,path⟩
    · exact ⟨j,c,path,hi,.inr result⟩
    · exact ⟨k,y,path,Nat.le_refl _,.inl rfl⟩
  obtain ⟨j,c,path,hi,result⟩ := endpoint
  have lo := path.fold (fun l _ => i ≤ l) (Nat.le_refl _)
    (fun _ _ _ _ bound _ _ => Nat.le_succ_of_le bound)
  have full := path.map (Q := fun l a d o => Edge e sig l a d o ∧ P l a d o)
    (fun _ _ _ _ edge check => ⟨edge,check⟩)
  obtain ⟨covered,atJ,checks⟩ := full.traced atI cov
  subst c
  exact ⟨j,lo,hi,result,covered,path,checks⟩

theorem traceThrough (h : PrefixPlan e sig P i b R)
    (atI : traceWith e sig b₀ i = b) (cov : CoveredPrefix e sig b₀ i) (le : i ≤ k)
    (noExit : ∀ j, i ≤ j → j < k → CoveredPrefix e sig b₀ j →
      R j (traceWith e sig b₀ j) → False) :
    CoveredPrefix e sig b₀ k ∧ Span e sig P i b k (traceWith e sig b₀ k) ∧
    ∀ l, i ≤ l → l < k →
      Edge e sig l (traceWith e sig b₀ l) (traceWith e sig b₀ (l+1)) (obsWith e sig b₀ l) ∧
      P l (traceWith e sig b₀ l) (traceWith e sig b₀ (l+1)) (obsWith e sig b₀ l) := by
  obtain ⟨j,lo,hi,out,covered,path,checks⟩ := h.traceBound atI cov le
  rcases Nat.lt_or_eq_of_le hi with lt | rfl
  · exact (noExit j lo lt covered (out.resolve_left (Nat.ne_of_lt lt))).elim
  · exact ⟨covered,path,checks⟩

theorem traced (h : PrefixPlan e sig P i b R) (impossible : ∀ {j c}, R j c → False)
    (atI : traceWith e sig b₀ i = b) (cov : CoveredPrefix e sig b₀ i) (le : i ≤ k) :
    CoveredPrefix e sig b₀ k ∧ Span e sig P i b k (traceWith e sig b₀ k) ∧
    ∀ l, i ≤ l → l < k →
      Edge e sig l (traceWith e sig b₀ l) (traceWith e sig b₀ (l+1)) (obsWith e sig b₀ l) ∧
      P l (traceWith e sig b₀ l) (traceWith e sig b₀ (l+1)) (obsWith e sig b₀ l) :=
  h.traceThrough atI cov le fun _ _ _ _ result => impossible result

theorem edge (h : PrefixPlan e sig P i b R) (impossible : ∀ {j c}, R j c → False)
    (atI : traceWith e sig b₀ i = b) (cov : CoveredPrefix e sig b₀ i) (le : i ≤ k) :
    Edge e sig k (traceWith e sig b₀ k) (traceWith e sig b₀ (k+1)) (obsWith e sig b₀ k) ∧
    P k (traceWith e sig b₀ k) (traceWith e sig b₀ (k+1)) (obsWith e sig b₀ k) :=
  (h.traced impossible atI cov (Nat.le_succ_of_le le)).2.2 k le (Nat.lt_succ_self _)

theorem checked (h : PrefixPlan e sig P i b R) (impossible : ∀ {j c}, R j c → False)
    (atI : traceWith e sig b₀ i = b) (cov : CoveredPrefix e sig b₀ i) (le : i ≤ k) :
    P k (traceWith e sig b₀ k) (traceWith e sig b₀ (k+1)) (obsWith e sig b₀ k) :=
  (h.edge impossible atI cov le).2

end PrefixPlan

end Kernel.Proofs.Direct.Resume
