import Kernel.Proofs.AssemblyTracePlan

namespace Kernel.Proofs.Direct.Resume
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {e : PlatformEnv} {sig : SignalSchedule} {P Q : Check}
  {i j n : Nat} {b c b₀ : PlatformState} {R S : Post}

def Follows (e : PlatformEnv) (sig : SignalSchedule) (P : Check) (R : Post) : Post :=
  fun i b => ∀ k, i ≤ k →
    (∃ j c, Span e sig P i b j c ∧ j ≤ k ∧ R j c) ∨ ∃ x, Span e sig P i b k x

theorem PlanCost.follows (path : PlanCost e sig P n i b R) : Follows e sig P R i b :=
  fun _ le => path.plan.until le

theorem Follows.prepend {o} (rest : Follows e sig P R (i+1) c)
    (edge : Edge e sig i b c o) (chk : P i b c o) : Follows e sig P R i b := by
  intro k le
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · exact .inr ⟨_,.zero _ _⟩
  have pre : Span e sig P i b (i+1) c := .snoc (.zero _ _) edge chk
  rcases rest k lt with ⟨j,x,last,hj,done⟩ | ⟨x,last⟩
  · exact .inl ⟨j,x,pre.trans last,hj,done⟩
  · exact .inr ⟨x,pre.trans last⟩

theorem Follows.bind (first : Follows e sig P R i b)
    (next : ∀ {k x}, R k x → Follows e sig P S k x) : Follows e sig P S i b := by
  intro k le
  rcases first k le with ⟨j,x,pre,hj,out⟩ | early
  · rcases next out k hj with ⟨l,y,last,hl,done⟩ | ⟨y,last⟩
    · exact .inl ⟨l,y,pre.trans last,hl,done⟩
    · exact .inr ⟨y,pre.trans last⟩
  · exact .inr early

theorem Follows.before (rest : Follows e sig P R i b) (atI : traceWith e sig b₀ i = b)
    (cov : CoveredPrefix e sig b₀ i) (le : i ≤ j)
    (stop : ∀ y o, ¬ P j (traceWith e sig b₀ j) y o) :
    ∃ l, i ≤ l ∧ l ≤ j ∧ Span e sig P i b l (traceWith e sig b₀ l) ∧
      R l (traceWith e sig b₀ l) := by
  have short : ∀ {l x}, Span e sig P i b l x → l ≤ j := by
    intro l x path
    apply Classical.byContradiction
    intro long
    exact stop _ _ ((path.traced atI cov).2.2 j le (Nat.lt_of_not_ge long))
  rcases rest (j+1) (Nat.le_succ_of_le le) with ⟨l,x,path,_,out⟩ | ⟨x,path⟩
  · have lo := path.fold (fun t _ => i ≤ t) (Nat.le_refl i)
      (fun _ _ _ _ h _ _ => Nat.le_succ_of_le h)
    refine ⟨l,lo,short path,?_⟩
    rw [(path.traced atI cov).2.1]
    exact ⟨path,out⟩
  · exact (Nat.not_succ_le_self j (short path)).elim

theorem PlanCost.mapFuture (path : PlanCost e sig P n i b R)
    (f : ∀ {k x y o}, Edge e sig k x y o → P k x y o →
      Follows e sig P R (k+1) y → Q k x y o) : PlanCost e sig Q n i b R := by
  induction path with
  | here result => exact .here result
  | @segment A G Inv Next Done a i b R start normal pause rank down zero post =>
    have suffix : ∀ {u t z}, Inv u t z → Follows e sig P R t z := by
      intro u t z inv
      exact (PlanCost.segment (G := G) (Inv := Inv) (Next := Next) (Done := Done)
        inv normal pause rank down zero post).follows
    refine .segment (G := G) (Inv := Inv) (Next := Next) (Done := Done)
      start ?_ ?_ rank down zero post
    · intro x k y h more block
      obtain ⟨z,d,o,mv,edge,chk,forward,carry⟩ := normal h more block
      exact ⟨z,d,o,mv,edge,f edge chk (suffix forward),forward,carry⟩
    · intro x k y h more go
      obtain ⟨l,d,det,forward,spent⟩ := pause h more go
      refine ⟨l,d,?_,forward,spent⟩
      have last := suffix forward
      cases det with
      | one edge chk => exact .one edge (f edge chk last)
      | two edge chk leave ret =>
        exact .two edge (f edge chk (last.prepend leave ret)) leave (f leave ret last)
  | bind _ next ih cont =>
    refine (ih ?_).bind fun h => cont h f
    intro k x y o edge hit out
    exact f edge hit (out.bind fun done => (next done).follows)

theorem PlanCost.mapAlong (path : PlanCost e sig P n i b R)
    (f : ∀ {k x y o}, Edge e sig k x y o → P k x y o →
      Span e sig P i b k x → Follows e sig P R (k+1) y → Q k x y o) :
    PlanCost e sig Q n i b R := by
  have future := path.mapFuture (Q := fun k x y o => P k x y o ∧ Follows e sig P R (k+1) y)
    (fun _ h rest => ⟨h,rest⟩)
  refine (future.mapState (Q := Q) (H := Span e sig P i b) (.zero _ _) ?_).weaken
    fun out => out.1
  intro k x y o edge h pre
  exact ⟨f edge h.1 pre h.2,pre.snoc edge h.1⟩

end Kernel.Proofs.Direct.Resume
