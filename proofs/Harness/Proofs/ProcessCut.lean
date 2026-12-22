import Harness.Spec.Headline.Run
import Harness.Proofs.FamilyChoice

namespace Harness.Proofs.ProcessCut

open Kernel.Spec.Guarantees Harness.Spec.Headline JobChannel.HTTPS.Agent
set_option autoImplicit false

private theorem first_match (p : Nat → Bool) (t : Nat) :
    match (List.range t).find? p with
    | none => ∀ j < t, ¬ p j
    | some k => k < t ∧ p k ∧ ∀ j < k, ¬ p j := by
  induction t with
  | zero => exact fun _ lt => (Nat.not_lt_zero _ lt).elim
  | succ t ih =>
    rw [List.range_succ, List.find?_append]
    cases q : (List.range t).find? p with
    | some k =>
      rw [q] at ih
      exact ⟨Nat.lt_succ_of_lt ih.1,ih.2⟩
    | none =>
      rw [q] at ih
      by_cases hit : p t = true
      · rw [List.find?_cons_of_pos hit]
        exact ⟨Nat.lt_succ_self _,hit,ih⟩
      · rw [List.find?_cons_of_neg hit]
        intro j lt
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with earlier | rfl
        · exact ih j earlier
        · exact hit

theorem start [deployment : Harness.Spec.Deployment] (r : KernelRun) (t : Nat) :
    userStart r t ≤ t ∧
    (FirstUser r.state (userStart r t) ∨
      (userStart r t = t ∧ ∀ j ≤ t, (r.state j).cpu.CPL ≠ 3)) := by
  have seen := first_match (fun j => (r.state j).cpu.CPL == 3) t
  unfold userStart
  cases q : (List.range t).find? (fun j => (r.state j).cpu.CPL == 3) with
  | some k =>
    rw [q] at seen
    refine ⟨Nat.le_of_lt seen.1,.inl ⟨?_,?_⟩⟩
    · exact eq_of_beq seen.2.1
    · exact fun j lt eq => seen.2.2 j lt (beq_iff_eq.mpr eq)
  | none =>
    rw [q] at seen
    have early : ∀ j < t, (r.state j).cpu.CPL ≠ 3 :=
      fun j lt eq => seen j lt (beq_iff_eq.mpr eq)
    refine ⟨Nat.le_refl _,?_⟩
    by_cases user : (r.state t).cpu.CPL = 3
    · exact .inl ⟨user,early⟩
    refine .inr ⟨rfl,?_⟩
    intro j le
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · exact early j lt
    · exact user

theorem covered {r : KernelRun} {t : Nat} (cov : r.Covered t) :
    r.Covered (userStart r t + (t - userStart r t)) := by
  rw [Nat.add_sub_of_le (start r t).1]
  exact cov

end Harness.Proofs.ProcessCut
