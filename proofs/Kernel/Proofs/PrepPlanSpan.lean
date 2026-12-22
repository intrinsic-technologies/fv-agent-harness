import Kernel.Proofs.PrepPlanStep
import Kernel.Proofs.CheckedExecution

namespace Kernel.Proofs.Direct.PrepPlan
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.Platform
open Kernel.Proofs.Checked.Execution
open Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {e : PlatformEnv} {h : Hardware} {sig : SignalSchedule}
variable {i j k n m : Nat} {s t u x : GrubBoot.State}

theorem run_add (first : GrubBoot.run e h sig x n = some s) (m : Nat) :
    GrubBoot.run e h sig x (n+m) = GrubBoot.run e h sig s m := by
  induction m with
  | zero => exact first
  | succ m ih => rw [Nat.add_succ,GrubBoot.run,ih,GrubBoot.run]

theorem run_terminal (done : terminal s = true) (n : Nat) :
    GrubBoot.run e h sig s n = some s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [GrubBoot.run,ih,Option.bind_some,step_terminal done]

theorem run_stutter (first : GrubBoot.run e h sig x n = some s)
    (done : terminal s = true) (le : n ≤ m) :
    GrubBoot.run e h sig x m = some s := by
  rw [← Nat.add_sub_of_le le,run_add first,run_terminal done]

inductive Span (e : PlatformEnv) (h : Hardware) (sig : SignalSchedule) :
    Nat → GrubBoot.State → Nat → GrubBoot.State → Prop
  | zero {i : Nat} {s : GrubBoot.State} : s.index = i → Span e h sig i s i s
  | snoc {i : Nat} {s : GrubBoot.State} {j : Nat} {t u : GrubBoot.State} : Span e h sig i s j t → Move e h (sig j) t u →
      Span e h sig i s (j+1) u

namespace Span

theorem start (path : Span e h sig i s j t) : s.index = i := by
  induction path with
  | zero atI => exact atI
  | snoc _ _ ih => exact ih

theorem finish (path : Span e h sig i s j t) : t.index = j := by
  induction path with
  | zero atI => exact atI
  | snoc _ edge ih => rw [edge.index,ih]

theorem le (path : Span e h sig i s j t) : i ≤ j := by
  induction path with
  | zero => exact Nat.le_refl _
  | snoc _ _ ih => exact Nat.le_succ_of_le ih

theorem one (atI : s.index = i) (edge : Move e h (sig i) s t) :
    Span e h sig i s (i+1) t :=
  .snoc (.zero atI) edge

theorem step (atI : s.index = i) (active : terminal s = false)
    (actual : GrubBoot.step e h sig s = some t) : Span e h sig i s (i+1) t := by
  subst i
  exact .one rfl (Move.ofStep active actual)

theorem trans (path : Span e h sig i s j t) (tail : Span e h sig j t k u) :
    Span e h sig i s k u := by
  induction tail with
  | zero => exact path
  | snoc _ edge ih => exact .snoc ih edge

theorem split (path : Span e h sig i s j t) (lo : i ≤ k) (hi : k ≤ j) :
    ∃ u, Span e h sig i s k u ∧ Span e h sig k u j t := by
  induction path with
  | zero atI =>
    have eq := Nat.le_antisymm lo hi
    subst k
    exact ⟨_,.zero atI,.zero atI⟩
  | snoc pre edge ih =>
    rcases Nat.lt_or_eq_of_le hi with lt | rfl
    · obtain ⟨v,left,right⟩ := ih (Nat.le_of_lt_succ lt)
      exact ⟨v,left,right.snoc edge⟩
    · have whole := pre.snoc edge
      exact ⟨_,whole,.zero whole.finish⟩

theorem last (path : Span e h sig i s (k+1) t) (lo : i ≤ k) :
    ∃ u, Span e h sig i s k u ∧ Move e h (sig k) u t := by
  cases path with
  | zero => omega
  | snoc pre edge => exact ⟨_,pre,edge⟩

theorem cut (path : Span e h sig i s j t) (lo : i ≤ k) (hi : k < j) :
    ∃ u v, Span e h sig i s k u ∧ Move e h (sig k) u v ∧ Span e h sig (k+1) v j t := by
  obtain ⟨v,left,right⟩ := path.split (Nat.le_succ_of_le lo) hi
  obtain ⟨u,pre,edge⟩ := left.last lo
  exact ⟨u,v,pre,edge,right⟩

theorem run (path : Span e h sig i s j t) :
    GrubBoot.run e h sig s (j-i) = some t := by
  induction path with
  | zero => rw [Nat.sub_self,GrubBoot.run]
  | snoc pre edge ih =>
    rw [Nat.succ_sub pre.le,GrubBoot.run,ih,Option.bind_some]
    rw [← pre.finish] at edge
    exact edge.step

theorem unique (path : Span e h sig i s j t) (other : Span e h sig i s j u) : t = u :=
  Option.some.inj (path.run.symm.trans other.run)

theorem active (path : Span e h sig i s j t) (lt : i < j) : terminal s = false := by
  obtain ⟨u,_,pre,edge,_⟩ := path.cut (Nat.le_refl _) lt
  have eq := pre.unique (.zero path.start)
  subst u
  exact edge.active

end Span

theorem run_iff (atI : s.index = i) :
    GrubBoot.run e h sig s n = some t ↔
      Span e h sig i s t.index t ∧ t.index ≤ i+n ∧ (t.index = i+n ∨ terminal t = true) := by
  constructor
  · intro actual
    induction n generalizing t with
    | zero =>
      rw [GrubBoot.run] at actual
      cases Option.some.inj actual
      rw [atI]
      exact ⟨.zero atI,Nat.le_refl _,.inl rfl⟩
    | succ n ih =>
      rw [GrubBoot.run] at actual
      cases prev : GrubBoot.run e h sig s n with
      | none =>
        rw [prev] at actual
        contradiction
      | some u =>
        rw [prev,Option.bind_some] at actual
        obtain ⟨path,bound,out⟩ := ih prev
        cases done : terminal u with
        | true =>
          rw [step_terminal done] at actual
          cases Option.some.inj actual
          exact ⟨path,by omega,.inr done⟩
        | false =>
          have edge := Move.ofStep done actual
          have atN := out.resolve_right (by simp [done])
          have index := edge.index
          exact ⟨index.symm ▸ path.snoc edge,by omega,.inl (by omega)⟩
  · rintro ⟨path,bound,out⟩
    rcases out with exactIndex | done
    · rw [← show t.index - i = n by omega]
      exact path.run
    · exact run_stutter path.run done (by omega)

end Kernel.Proofs.Direct.PrepPlan
