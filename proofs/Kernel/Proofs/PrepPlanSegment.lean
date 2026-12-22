import Kernel.Proofs.PrepPlanSpan

namespace Kernel.Proofs.Direct.PrepPlan
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.Platform
open Kernel.Spec.Execution
open Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

abbrev Predicate := GrubBoot.State → Prop

variable {e : PlatformEnv} {h : Hardware} {sig : SignalSchedule} {P Q : Predicate}
variable {i j k n : Nat} {s t u : GrubBoot.State}

structure Segment (e : PlatformEnv) (h : Hardware) (sig : SignalSchedule)
    (P : Predicate) (i : Nat) (s : GrubBoot.State) (j : Nat) (t : GrubBoot.State) : Prop where
  path : Span e h sig i s j t
  holds : ∀ {k u}, Span e h sig i s k u → k ≤ j → P u

namespace Segment

theorem zero (index : s.index = i) (init : P s) : Segment e h sig P i s i s := by
  refine ⟨.zero index,?_⟩
  intro k u pre hi
  have eq := Nat.le_antisymm pre.le hi
  subst k
  exact (pre.unique (.zero index)).symm ▸ init

theorem start (seg : Segment e h sig P i s j t) : P s :=
  seg.holds (.zero seg.path.start) seg.path.le

theorem finish (seg : Segment e h sig P i s j t) : P t :=
  seg.holds seg.path (Nat.le_refl _)

theorem snoc (seg : Segment e h sig P i s j t) (edge : Move e h (sig j) t u) (post : P u) :
    Segment e h sig P i s (j+1) u := by
  have whole := seg.path.snoc edge
  refine ⟨whole,?_⟩
  intro k x pre hi
  rcases Nat.lt_or_eq_of_le hi with lt | rfl
  · exact seg.holds pre (Nat.le_of_lt_succ lt)
  · exact (pre.unique whole).symm ▸ post

theorem one (index : s.index = i) (init : P s) (edge : Move e h (sig i) s t) (post : P t) :
    Segment e h sig P i s (i+1) t :=
  (zero index init).snoc edge post

theorem trans (seg : Segment e h sig P i s j t) (tail : Segment e h sig P j t k u) :
    Segment e h sig P i s k u := by
  refine ⟨seg.path.trans tail.path,?_⟩
  intro l y pre hi
  rcases Nat.le_total l j with left | right
  · exact seg.holds pre left
  · obtain ⟨x,toX,fromX⟩ := pre.split seg.path.le right
    have eq := toX.unique seg.path
    subst x
    exact tail.holds fromX hi

theorem «prefix» (seg : Segment e h sig P i s j t)
    (pre : Span e h sig i s k u) (hi : k ≤ j) : Segment e h sig P i s k u :=
  ⟨pre,fun path bound => seg.holds path (Nat.le_trans bound hi)⟩

theorem split (seg : Segment e h sig P i s j t) (lo : i ≤ k) (hi : k ≤ j) :
    ∃ u, Segment e h sig P i s k u ∧ Segment e h sig P k u j t := by
  obtain ⟨x,left,right⟩ := seg.path.split lo hi
  exact ⟨x,seg.prefix left hi,right,fun path bound => seg.holds (left.trans path) bound⟩

end Segment

end Kernel.Proofs.Direct.PrepPlan
