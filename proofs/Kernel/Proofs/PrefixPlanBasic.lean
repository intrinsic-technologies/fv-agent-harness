import Kernel.Proofs.PlanHistory

namespace Kernel.Proofs.Direct.Resume
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {e : PlatformEnv} {sig : SignalSchedule} {P Q : Check} {R S : Post}
variable {i k n p : Nat} {b c x : PlatformState} {o : StepObs}

def PrefixPlan (e : PlatformEnv) (sig : SignalSchedule) (P : Check)
    (i : Nat) (b : PlatformState) (R : Post) : Prop :=
  ∀ k, i ≤ k → (∃ j c, Span e sig P i b j c ∧ j ≤ k ∧ R j c) ∨
    ∃ x, Span e sig P i b k x

theorem Plan.toPrefix (h : Plan e sig P i b R) : PrefixPlan e sig P i b R :=
  fun _ le => h.until le

theorem PlanCost.toPrefix (h : PlanCost e sig P n i b R) : PrefixPlan e sig P i b R :=
  h.plan.toPrefix

namespace PrefixPlan

theorem here (result : R i b) : PrefixPlan e sig P i b R :=
  fun _ le => .inl ⟨i,b,.zero _ _,le,result⟩

theorem bind (h : PrefixPlan e sig P i b R)
    (next : ∀ {j c}, R j c → PrefixPlan e sig P j c S) :
    PrefixPlan e sig P i b S := by
  intro k le
  rcases h k le with ⟨j,c,pre,hj,result⟩ | path
  · rcases next result k hj with ⟨l,d,tail,hl,done⟩ | ⟨y,tail⟩
    · exact .inl ⟨l,d,pre.trans tail,hl,done⟩
    · exact .inr ⟨y,pre.trans tail⟩
  · exact .inr path

theorem weaken (h : PrefixPlan e sig P i b R) (f : ∀ {j c}, R j c → S j c) :
    PrefixPlan e sig P i b S :=
  h.bind fun result => here (f result)

theorem map (h : PrefixPlan e sig P i b R)
    (f : ∀ k x y o, Edge e sig k x y o → P k x y o → Q k x y o) :
    PrefixPlan e sig Q i b R := by
  intro k le
  rcases h k le with ⟨j,c,pre,hj,result⟩ | ⟨y,pre⟩
  · exact .inl ⟨j,c,pre.map f,hj,result⟩
  · exact .inr ⟨y,pre.map f⟩

theorem step (edge : Edge e sig i b c o) (check : P i b c o) (result : R (i+1) c) :
    PrefixPlan e sig P i b R := by
  intro k le
  rcases Nat.lt_or_eq_of_le le with lt | rfl
  · exact .inl ⟨_,_,.snoc (.zero _ _) edge check,lt,result⟩
  · exact .inr ⟨_,.zero _ _⟩

theorem cons (edge : Edge e sig i b c o) (check : P i b c o)
    (tail : PrefixPlan e sig P (i+1) c R) : PrefixPlan e sig P i b R :=
  (step (R := fun j y => PrefixPlan e sig P j y R) edge check tail).bind fun h => h

theorem history (h : PrefixPlan e sig P i b R) :
    PrefixPlan e sig P i b (fun j c => Span e sig P i b j c ∧ R j c) := by
  intro k le
  rcases h k le with ⟨j,c,pre,hj,result⟩ | path
  · exact .inl ⟨j,c,pre,hj,pre,result⟩
  · exact .inr path

theorem throughUntil (h : PrefixPlan e sig P i b R) (le : i ≤ k)
    (noExit : ∀ {j c}, Span e sig P i b j c → j < k → R j c → False) :
    ∃ y, Span e sig P i b k y := by
  rcases h k le with ⟨j,c,pre,hj,result⟩ | path
  · rcases Nat.lt_or_eq_of_le hj with lt | rfl
    · exact (noExit pre lt result).elim
    · exact ⟨c,pre⟩
  · exact path

end PrefixPlan

theorem PlanCost.positive (h : PlanCost e sig P n i b R) (positive : 0 < n) :
    PrefixPlan e sig P i b (fun j c => i < j ∧ R j c) := by
  apply h.history.toPrefix.weaken
  rintro j c ⟨_,bound,result⟩
  exact ⟨by omega,result⟩

end Kernel.Proofs.Direct.Resume
