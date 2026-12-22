import Harness.Proofs.ProcessCoreJournal
import Harness.Proofs.ProcessCoreEvents

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ProcessCore
open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Execution
variable {r : KernelRun} {k n i j : Nat}

theorem controller_pid (kernel : Kernel) (cov : r.Covered j) (user : User r.state j 2) :
    pid r.state j 2 = 3 := by
  have policy := ((((kernel.confinement.transport r.signals).2 _ _ _ r.boot).2.2 j cov).2.2.2.2.2.1 user.1)
  obtain ⟨slot,active,live,_⟩ := policy.1
  obtain rfl : slot = 2 := Option.some.inj (active.symm.trans user.2)
  obtain ⟨_,_,lo,_,orig⟩ := (policy.2.2.2 2 (.inl live)).1 (by decide)
  exact (orig j lo (Nat.le_refl _)).2.1

private theorem earliest {P : Nat → Prop} (h : P n) :
    ∃ j ≤ n, P j ∧ ∀ i < j, ¬ P i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases prior : ∃ i < n, P i
    · obtain ⟨i,lt,pre⟩ := prior
      obtain ⟨j,le,hit,none⟩ := ih i lt pre
      exact ⟨j,by omega,hit,none⟩
    · exact ⟨n,Nat.le_refl _,h,fun i lt hit => prior ⟨i,lt,hit⟩⟩

theorem first_visit (first : FirstUser r.state k) :
    (∀ i ≤ n, ¬ User r.state (k+i) 2) ∨ ∃ i ≤ n, FirstVisit r.state 2 (k+i) := by
  by_cases hit : ∃ t ≤ n, User r.state (k+t) 2
  · obtain ⟨t,hi,user⟩ := hit
    obtain ⟨u,le,visit,none⟩ := earliest (P := fun j => User r.state j 2) user
    have lo : k ≤ u := Nat.le_of_not_gt fun h => first.2 u h visit.1
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
    exact .inr ⟨i,by omega,visit,none⟩
  · exact .inl fun i le user => hit ⟨i,le,user⟩

theorem next_visit (kernel : Kernel) (cov : r.Covered (k+n)) (start : User r.state (k+i) 2) :
    Away r.state 2 (k+i) (k+n+1) ∨
      ∃ j ≤ n, i < j ∧ ProcessView.Next r.state 2 (k+i) (k+j) := by
  by_cases hit : ∃ t ≤ k+n, k+i < t ∧ User r.state t 2
  · obtain ⟨t,hi,user⟩ := hit
    obtain ⟨u,le,⟨lt,visit⟩,none⟩ :=
      earliest (P := fun j => k+i < j ∧ User r.state j 2) user
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ u by omega)
    refine .inr ⟨j,by omega,by omega,start,lt,fun m a b h => none m b ⟨a,h⟩,visit,?_⟩
    exact (controller_pid kernel (cov.mono (by omega)) visit).trans
      (controller_pid kernel (cov.mono (by omega)) start).symm
  · exact .inl fun t lo hi user => hit ⟨t,by omega,lo,user⟩

theorem quiet_after_exit (kernel : Kernel) (first : FirstUser r.state k)
    (cov : r.Covered (k+n)) (view : CoreView r k n)
    (lt : i < n) (call : Call large r.state 2 (k+i)) (exit : nr r.state (k+i) = 25) :
    Core.Unobserved (Pipes.processTape r k) i n := by
  have user : User r.state (k+i) 2 := ⟨call.1,call.2.1⟩
  have ended : ProcessView.Exit r.state 2 (k+i) (k+n) := view.exit 2 (k+i) (by omega) (by omega) call exit
  obtain ⟨_,hist,_⟩ := view.pipes
  have ok := view.checked kernel first
  refine ⟨Nat.le_of_lt lt,?_⟩
  intro t lo hi d
  apply Classical.byContradiction
  intro event
  obtain ⟨j,_,a,b,orig⟩ := since_user kernel cov ok hist user lo hi event
  rcases Nat.eq_or_lt_of_le a with rfl | later
  · have op := orig.operation
    rw [exit] at op
    rcases op with ⟨h,_⟩ | h <;> cases d <;> revert h <;> decide
  · have u : User r.state (k+j) 2 := ⟨orig.call.1,orig.call.2.1⟩
    exact ended (k+j) (by omega) (by omega) u
      ((controller_pid kernel (cov.mono (by omega)) u).trans
        (controller_pid kernel (cov.mono (by omega)) user).symm)

end JobChannel.HTTPS.Agent.ProcessCore
