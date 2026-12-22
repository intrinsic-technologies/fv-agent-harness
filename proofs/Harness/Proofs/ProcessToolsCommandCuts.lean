import Harness.Proofs.ProcessToolsInitial
import Harness.Proofs.ProcessCut

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 900000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (FirstVisit Next User)
open Harness.Spec.Runtime Harness.Spec.Headline
open ToolsShared

variable {r : KernelRun} {k n j : Nat}

def CommandVisit (r : KernelRun) (k j : Nat) : Prop :=
  (∃ s, Active r j 1 s ∧ OffGate s) ∨
  (∃ i f s t, Parsing r k j i f s t)

theorem CommandVisit.checked (h : CommandVisit r k j) : CheckedAt r k j := by
  rcases h with ⟨_,active,off⟩ | ⟨_,_,_,_,parsing⟩
  · exact off.checked active.toSample
  · exact parsing.checked

structure VisitPlan (r : KernelRun) (k n : Nat) (P : Nat → Prop) : Prop where
  start : ∀ j, k ≤ j → j ≤ k+n → FirstVisit r.state 1 j → P j
  step : ∀ j l, k ≤ j → l ≤ k+n → Next r.state 1 j l → P j → P l
  view : ∀ j, k ≤ j → j ≤ k+n → User r.state j 1 → P j → CommandVisit r k j

theorem VisitPlan.commands {P : Nat → Prop} (plan : VisitPlan r k n P)
    (kernel : Kernel) (first : FirstUser r.state k) (cov : r.Covered (k+n)) :
    CommandsAccepted r k n := by
  have all := visit_induction kernel cov first P plan.start plan.step
  intro j lo hi user
  exact (plan.view j lo hi user (all j lo hi user)).checked

def CommandPlans : Prop :=
  ∀ (r : KernelRun) (ed : JobChannel.Controller.Edition), PinnedRun r ed →
    ∀ k n, FirstUser r.state k → r.Covered (k+n) → ∃ P, VisitPlan r k n P

def CommandCuts : Prop :=
  ∀ (r : KernelRun) (ed : JobChannel.Controller.Edition), PinnedRun r ed →
    ∀ t, r.Covered t → CommandsAccepted r (userStart r t) (t-userStart r t)

theorem commandCuts (kernel : Kernel) (plans : CommandPlans) : CommandCuts := by
  intro r ed pinned t cov
  have cut := Harness.Proofs.ProcessCut.covered cov
  obtain ⟨le,first | ⟨_,early⟩⟩ := Harness.Proofs.ProcessCut.start r t
  · obtain ⟨_,plan⟩ := plans r ed pinned _ _ first cut
    exact plan.commands kernel first cut
  · intro j _ hi user
    rw [Nat.add_sub_of_le le] at hi
    exact (early j hi user.1).elim

end JobChannel.HTTPS.Agent.ProcessTools
