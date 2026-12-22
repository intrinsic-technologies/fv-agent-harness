import Kernel.Proofs.Direct

namespace Kernel.Proofs.Direct.Resume
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

universe u
variable {A : Type u} {e : PlatformEnv} {sig : SignalSchedule}
variable {P Q : Check} {i j k : Nat} {b c d x b₀ : PlatformState}
variable {a a' a'' : A}

abbrev Assertion (A : Type u) := A → Nat → PlatformState → Prop
abbrev Gate := Nat → PlatformState → Prop

variable {Inv : Assertion A} {G : Gate} {Next : A → A → Prop}

inductive Detour (e : PlatformEnv) (sig : SignalSchedule) (P : Check)
    (i : Nat) (b : PlatformState) : Nat → PlatformState → Prop
  | one {c o} : Edge e sig i b c o → P i b c o → Detour e sig P i b (i+1) c
  | two {d c o r} : Edge e sig i b d o → P i b d o →
      Edge e sig (i+1) d c r → P (i+1) d c r → Detour e sig P i b (i+2) c

theorem Detour.span (h : Detour e sig P i b j c) : Span e sig P i b j c := by
  cases h with
  | one edge chk => exact .snoc (.zero _ _) edge chk
  | two edge chk ret chk' => exact .snoc (.snoc (.zero _ _) edge chk) ret chk'

theorem Detour.length (h : Detour e sig P i b j c) : j = i+1 ∨ j = i+2 := by
  cases h
  · exact .inl rfl
  · exact .inr rfl

theorem Detour.lt (h : Detour e sig P i b j c) : i < j := by
  have := h.length
  omega

theorem Detour.map (h : Detour e sig P i b j c)
    (f : ∀ k x y o, Edge e sig k x y o → P k x y o → Q k x y o) :
    Detour e sig Q i b j c := by
  cases h with
  | one edge chk => exact .one edge (f _ _ _ _ edge chk)
  | two edge chk ret chk' => exact .two edge (f _ _ _ _ edge chk) ret (f _ _ _ _ ret chk')

inductive Hop (e : PlatformEnv) (sig : SignalSchedule) (P : Check)
    (G : Gate) (Inv : Assertion A) (Next : A → A → Prop) (a : A)
    (i : Nat) (b : PlatformState) : A → Nat → PlatformState → Prop
  | normal {a' : A} {c : PlatformState} {o : StepObs} : ¬ G i b → Next a a' → Edge e sig i b c o →
      P i b c o → Inv a' (i+1) c → Hop e sig P G Inv Next a i b a' (i+1) c
  | pause {j : Nat} {c : PlatformState} : G i b → Detour e sig P i b j c → Inv a j c →
      Hop e sig P G Inv Next a i b a j c

theorem Hop.span (h : Hop e sig P G Inv Next a i b a' j c) : Span e sig P i b j c := by
  cases h with
  | normal _ _ edge chk _ => exact .snoc (.zero _ _) edge chk
  | pause _ det _ => exact det.span

theorem Hop.finish (h : Hop e sig P G Inv Next a i b a' j c) : Inv a' j c := by
  cases h with
  | normal _ _ _ _ inv | pause _ _ inv => exact inv

theorem Hop.lt (h : Hop e sig P G Inv Next a i b a' j c) : i < j := by
  cases h with
  | normal => exact Nat.lt_succ_self _
  | pause _ det _ => exact det.lt

inductive Lift (e : PlatformEnv) (sig : SignalSchedule) (P : Check)
    (G : Gate) (Inv : Assertion A) (Next : A → A → Prop) :
    A → Nat → PlatformState → A → Nat → PlatformState → Prop
  | zero {a : A} {i : Nat} {b : PlatformState} : Inv a i b → Lift e sig P G Inv Next a i b a i b
  | snoc {a : A} {i : Nat} {b : PlatformState} {a' : A} {j : Nat} {c : PlatformState}
      {a'' : A} {k : Nat} {d : PlatformState} : Lift e sig P G Inv Next a i b a' j c →
      Hop e sig P G Inv Next a' j c a'' k d → Lift e sig P G Inv Next a i b a'' k d

theorem Lift.start (h : Lift e sig P G Inv Next a i b a' j c) : Inv a i b := by
  induction h with
  | zero inv => exact inv
  | snoc _ _ ih => exact ih

theorem Lift.finish (h : Lift e sig P G Inv Next a i b a' j c) : Inv a' j c := by
  cases h with
  | zero inv => exact inv
  | snoc _ step => exact step.finish

theorem Lift.le (h : Lift e sig P G Inv Next a i b a' j c) : i ≤ j := by
  induction h with
  | zero => exact Nat.le_refl _
  | snoc _ step ih => exact Nat.le_trans ih (Nat.le_of_lt step.lt)

theorem Lift.span (h : Lift e sig P G Inv Next a i b a' j c) : Span e sig P i b j c := by
  induction h with
  | zero => exact .zero _ _
  | snoc _ step ih => exact ih.trans step.span

def Cut (e : PlatformEnv) (sig : SignalSchedule) (P : Check)
    (G : Gate) (Inv : Assertion A) (Next : A → A → Prop)
    (a : A) (i : Nat) (b : PlatformState) (a' : A) (j : Nat) (c : PlatformState)
    (k : Nat) (x : PlatformState) : Prop :=
  (∃ m, Lift e sig P G Inv Next a i b m k x ∧ Lift e sig P G Inv Next m k x a' j c) ∨
  ∃ m n y z o r, k = n+1 ∧ Lift e sig P G Inv Next a i b m n y ∧ G n y ∧
    Edge e sig n y x o ∧ P n y x o ∧ Edge e sig k x z r ∧ P k x z r ∧
    Lift e sig P G Inv Next m (k+1) z a' j c

theorem Cut.spans (h : Cut e sig P G Inv Next a i b a' j c k x) :
    Span e sig P i b k x ∧ Span e sig P k x j c := by
  rcases h with ⟨_,pre,post⟩ | ⟨_,_,_,_,_,_,rfl,pre,_,edge,chk,ret,chk',post⟩
  · exact ⟨pre.span,post.span⟩
  · exact ⟨.snoc pre.span edge chk, (Span.snoc (.zero _ _) ret chk').trans post.span⟩

theorem Lift.cut (h : Lift e sig P G Inv Next a i b a' j c) (hi : i ≤ k) (hj : k ≤ j) :
    ∃ x, Cut e sig P G Inv Next a i b a' j c k x := by
  induction h with
  | zero inv =>
    have eq := Nat.le_antisymm hj hi
    subst k
    exact ⟨_,.inl ⟨_,.zero inv,.zero inv⟩⟩
  | @snoc m n y l p z pre step ih =>
    by_cases hkn : k ≤ n
    · obtain ⟨x,hx⟩ := ih hkn
      refine ⟨x,?_⟩
      rcases hx with ⟨_,h₁,h₂⟩ | ⟨_,_,_,_,_,_,eq,h₁,g,edge,chk,ret,chk',h₂⟩
      · exact .inl ⟨_,h₁,h₂.snoc step⟩
      · exact .inr ⟨_,_,_,_,_,_,eq,h₁,g,edge,chk,ret,chk',h₂.snoc step⟩
    rcases Nat.lt_or_eq_of_le hj with hk | rfl
    · cases step with
      | normal => omega
      | pause g det inv =>
        cases det with
        | one => omega
        | two edge chk ret chk' =>
          have eq : k = n+1 := by omega
          subst k
          exact ⟨_,.inr ⟨_,_,_,_,_,_,rfl,pre,g,edge,chk,ret,chk',.zero inv⟩⟩
    · exact ⟨_,.inl ⟨_,pre.snoc step,.zero step.finish⟩⟩

theorem Lift.split (h : Lift e sig P G Inv Next a i b a' j c) (hi : i ≤ k) (hj : k ≤ j) :
    ∃ x, Span e sig P i b k x ∧ Span e sig P k x j c ∧ Cut e sig P G Inv Next a i b a' j c k x := by
  obtain ⟨x,hx⟩ := h.cut hi hj
  exact ⟨x,hx.spans.1,hx.spans.2,hx⟩

end Kernel.Proofs.Direct.Resume
