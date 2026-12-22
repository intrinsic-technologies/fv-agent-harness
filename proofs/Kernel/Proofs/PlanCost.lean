import Kernel.Proofs.ResumePlan

namespace Kernel.Proofs.Direct.Resume
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {e : PlatformEnv} {sig : SignalSchedule} {P Q : Check}
variable {i j k n m cut : Nat} {b c b₀ : PlatformState} {R S : Post}

inductive PlanCost (e : PlatformEnv) (sig : SignalSchedule) (P : Check) :
    Nat → Nat → PlatformState → Post → Prop
  | here {i : Nat} {b : PlatformState} {R : Post} :
      R i b → PlanCost e sig P 0 i b R
  | segment {A : Type} {G : Gate} {Inv : Assertion A} {Next : A → A → Prop}
      {Done : A → Prop} {a : A} {i : Nat} {b : PlatformState} {R : Post} :
      Inv a i b → Normal e sig P G Inv Next Done → Pauses e sig P G Inv Done →
      (rank : A → Nat) → (∀ {a a'}, Next a a' → rank a = rank a' + 1) →
      (∀ {a}, Done a → rank a = 0) → (∀ {a j c}, Done a → Inv a j c → R j c) →
      PlanCost e sig P (rank a) i b R
  | bind {n m i : Nat} {b : PlatformState} {R S : Post} :
      PlanCost e sig P n i b R → (∀ {j c}, R j c → PlanCost e sig P m j c S) →
      PlanCost e sig P (n + m) i b S

theorem PlanCost.weaken (path : PlanCost e sig P n i b R) (f : ∀ {j c}, R j c → S j c) :
    PlanCost e sig P n i b S :=
  path.bind (m := 0) fun result => .here (f result)

theorem PlanCost.recount (path : PlanCost e sig P n i b R) (eq : n = m) :
    PlanCost e sig P m i b R :=
  eq ▸ path

theorem PlanCost.plan (path : PlanCost e sig P n i b R) : Plan e sig P i b R := by
  induction path with
  | here result => exact .here result
  | @segment A G Inv Next Done a i b R init normal pause rank down zero post =>
    exact .segment (G := G) (Inv := Inv) (Next := Next) (Done := Done)
      init normal pause rank (fun mv => by rw [down mv]; exact Nat.lt_succ_self _) post
  | bind _ _ ih next => exact .bind ih (fun result => next result)

theorem PlanCost.map (path : PlanCost e sig P n i b R)
    (f : ∀ k x y o, Edge e sig k x y o → P k x y o → Q k x y o) :
    PlanCost e sig Q n i b R := by
  induction path with
  | here result => exact .here result
  | @segment A G Inv Next Done a i b R init normal pause rank down zero post =>
    refine .segment (G := G) (Inv := Inv) (Next := Next) (Done := Done)
      init ?_ ?_ rank down zero post
    · intro m k x inv more g
      obtain ⟨_,_,_,mv,edge,chk,inv',carry⟩ := normal inv more g
      exact ⟨_,_,_,mv,edge,f _ _ _ _ edge chk,inv',carry⟩
    · intro m k x inv more g
      obtain ⟨_,_,det,inv',spent⟩ := pause inv more g
      exact ⟨_,_,det.map f,inv',spent⟩
  | bind _ _ ih next => exact .bind ih (fun result => next result)

theorem Lift.rank_elapsed {A : Type} {G : Gate} {Inv : Assertion A}
    {Next : A → A → Prop} {a a' : A}
    (path : Lift e sig P G Inv Next a i b a' j c) (rank : A → Nat)
    (down : ∀ {a a'}, Next a a' → rank a = rank a' + 1) :
    i + rank a ≤ j + rank a' := by
  induction path with
  | zero _ => exact Nat.le_refl _
  | snoc _ step ih =>
    cases step with
    | normal _ mv _ _ _ =>
      have := down mv
      omega
    | pause _ det _ =>
      have := det.lt
      omega

theorem PlanCost.until (path : PlanCost e sig P n i b R) (le : i ≤ k) :
    (∃ j c, Span e sig P i b j c ∧ i + n ≤ j ∧ j ≤ k ∧ R j c) ∨
      ∃ x, Span e sig P i b k x := by
  induction path with
  | here result => exact .inl ⟨_,_,.zero _ _,Nat.le_refl _,le,result⟩
  | @segment A G Inv Next Done a i b R init normal pause rank down zero post =>
    obtain ⟨z,j,c,seg,last⟩ := through (e := e) (sig := sig) (P := P)
      (G := G) (Inv := Inv) (Next := Next) (Done := Done) normal pause init k
    rcases Nat.lt_or_ge j k with hj | hj
    · have done := last.resolve_right (Nat.not_le.mpr hj)
      have lo := seg.rank_elapsed rank down
      rw [zero done,Nat.add_zero] at lo
      exact .inl ⟨_,_,seg.span,lo,Nat.le_of_lt hj,post done seg.finish⟩
    · obtain ⟨x,pre,_⟩ := seg.split le hj
      exact .inr ⟨x,pre⟩
  | bind _ _ ih next =>
    rcases ih le with ⟨j,c,pre,first,hj,result⟩ | early
    · rcases next result hj with ⟨l,z,last,second,hl,done⟩ | ⟨x,last⟩
      · exact .inl ⟨l,z,pre.trans last,by omega,hl,done⟩
      · exact .inr ⟨x,pre.trans last⟩
    · exact .inr early

theorem PlanCost.finish (path : PlanCost e sig P n i b R) (stop : Ceases sig cut) :
    ∃ j c, Span e sig P i b j c ∧ i + n ≤ j ∧
      j + 2 * budget sig cut j c ≤ i + n + 2 * budget sig cut i b ∧ R j c := by
  induction path with
  | here result => exact ⟨_,_,.zero _ _,Nat.le_refl _,Nat.le_refl _,result⟩
  | @segment A G Inv Next Done a i b R init normal pause rank down zero post =>
    obtain ⟨z,j,c,seg,done,hi⟩ := Kernel.Proofs.Direct.Resume.complete
      (e := e) (sig := sig) (P := P) (G := G) (Inv := Inv) (Next := Next) (Done := Done)
      normal pause rank (fun mv => by rw [down mv]; exact Nat.lt_succ_self _) stop init
    have lo := seg.rank_elapsed rank down
    unfold cost at hi
    rw [zero done] at lo hi
    exact ⟨_,_,seg.span,by omega,by omega,post done seg.finish⟩
  | bind _ _ ih next =>
    obtain ⟨j,c,pre,lo,hi,result⟩ := ih
    obtain ⟨l,z,last,lo',hi',done⟩ := next result
    exact ⟨l,z,pre.trans last,by omega,by omega,done⟩

end Kernel.Proofs.Direct.Resume
