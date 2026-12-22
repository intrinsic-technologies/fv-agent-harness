import Kernel.Proofs.ResumeProgress

namespace Kernel.Proofs.Direct.Resume
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {e : PlatformEnv} {sig : SignalSchedule} {P Q : Check}
variable {i k n : Nat} {b b₀ : PlatformState}

abbrev Post := Nat → PlatformState → Prop
variable {R S : Post}

inductive Plan (e : PlatformEnv) (sig : SignalSchedule) (P : Check) :
    Nat → PlatformState → Post → Prop
  | here {i : Nat} {b : PlatformState} {R : Post} :
      R i b → Plan e sig P i b R
  | segment {A : Type} {G : Gate} {Inv : Assertion A} {Next : A → A → Prop}
      {Done : A → Prop} {a : A} {i : Nat} {b : PlatformState} {R : Post} :
      Inv a i b → Normal e sig P G Inv Next Done → Pauses e sig P G Inv Done →
      (rank : A → Nat) → (∀ {a a'}, Next a a' → rank a' < rank a) →
      (∀ {a j c}, Done a → Inv a j c → R j c) → Plan e sig P i b R
  | bind {i : Nat} {b : PlatformState} {R S : Post} :
      Plan e sig P i b R → (∀ {j c}, R j c → Plan e sig P j c S) →
      Plan e sig P i b S

theorem Plan.weaken (h : Plan e sig P i b R) (f : ∀ {j c}, R j c → S j c) :
    Plan e sig P i b S :=
  h.bind fun result => .here (f result)

theorem Plan.map (h : Plan e sig P i b R)
    (f : ∀ k x y o, Edge e sig k x y o → P k x y o → Q k x y o) :
    Plan e sig Q i b R := by
  induction h with
  | here result => exact .here result
  | @segment A G Inv Next Done a i b R init normal pause rank down post =>
    refine .segment (G := G) (Inv := Inv) (Next := Next) (Done := Done)
      init ?_ ?_ rank down post
    · intro m k x inv more g
      obtain ⟨_,_,_,mv,edge,chk,inv',carry⟩ := normal inv more g
      exact ⟨_,_,_,mv,edge,f _ _ _ _ edge chk,inv',carry⟩
    · intro m k x inv more g
      obtain ⟨_,_,det,inv',spent⟩ := pause inv more g
      exact ⟨_,_,det.map f,inv',spent⟩
  | bind _ _ ih next => exact .bind ih (fun result => next result)

theorem Plan.until (h : Plan e sig P i b R) (le : i ≤ k) :
    (∃ j c, Span e sig P i b j c ∧ j ≤ k ∧ R j c) ∨ ∃ x, Span e sig P i b k x := by
  induction h with
  | here result => exact .inl ⟨_,_,.zero _ _,le,result⟩
  | @segment A G Inv Next Done a i b R init normal pause rank down post =>
    obtain ⟨m,j,c,path,done⟩ := through (e := e) (sig := sig) (P := P)
      (G := G) (Inv := Inv) (Next := Next) (Done := Done) normal pause init k
    rcases Nat.lt_or_ge j k with hj | hj
    · exact .inl ⟨_,_,path.span,Nat.le_of_lt hj,
        post (done.resolve_right (Nat.not_le.mpr hj)) path.finish⟩
    · obtain ⟨x,pre,_⟩ := path.split le hj
      exact .inr ⟨x,pre⟩
  | bind _ _ ih next =>
    rcases ih le with ⟨j,c,pre,hj,result⟩ | finished
    · rcases next result hj with ⟨n,y,last,hn,done⟩ | ⟨x,last⟩
      · exact .inl ⟨n,y,pre.trans last,hn,done⟩
      · exact .inr ⟨x,pre.trans last⟩
    · exact .inr finished

theorem Plan.run (h : Plan e sig P i b R) (stop : Ceases sig n) :
    ∃ j c, Span e sig P i b j c ∧ i ≤ j ∧ R j c := by
  induction h with
  | here result => exact ⟨_,_,.zero _ _,Nat.le_refl _,result⟩
  | @segment A G Inv Next Done a i b R init normal pause rank down post =>
    obtain ⟨m,j,c,path,done,_⟩ := Kernel.Proofs.Direct.Resume.complete (e := e)
      (sig := sig) (P := P) (G := G) (Inv := Inv) (Next := Next) (Done := Done)
      normal pause rank down stop init
    exact ⟨_,_,path.span,path.le,post done path.finish⟩
  | bind _ _ ih next =>
    obtain ⟨j,c,pre,hj,result⟩ := ih
    obtain ⟨l,z,last,hl,done⟩ := next result
    exact ⟨l,z,pre.trans last,Nat.le_trans hj hl,done⟩

theorem Plan.traced (h : Plan e sig P i b R) (stop : Ceases sig n)
    (atI : traceWith e sig b₀ i = b) (cov : CoveredPrefix e sig b₀ i) :
    ∃ j, i ≤ j ∧ CoveredPrefix e sig b₀ j ∧ R j (traceWith e sig b₀ j) ∧
      ∀ k, i ≤ k → k < j →
        P k (traceWith e sig b₀ k) (traceWith e sig b₀ (k+1)) (obsWith e sig b₀ k) := by
  obtain ⟨j,c,path,le,result⟩ := h.run stop
  obtain ⟨covered,atJ,checks⟩ := path.traced atI cov
  exact ⟨j,le,covered,atJ.symm ▸ result,checks⟩

end Kernel.Proofs.Direct.Resume
