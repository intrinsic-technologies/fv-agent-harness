import Kernel.Proofs.PlanHistory

namespace Kernel.Proofs.Direct.RunGuardCold.Cost
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Resume

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {e : PlatformEnv} {sig : SignalSchedule} {P : Check} {R S : Post}
  {i j n m : Nat} {x y z : PlatformState} {o : StepObs}

def AtState (j : Nat) (y : PlatformState) : Post :=
  fun k c => k = j ∧ c = y

inductive PausedTo (e : PlatformEnv) (sig : SignalSchedule) (P : Check)
    (gate inv : Gate) (j : Nat) (y : PlatformState) : Nat → PlatformState → Prop where
  | here : PausedTo e sig P gate inv j y j y
  | more {k a l c} : inv k a → gate k a → Detour e sig P k a l c → Consumes sig k a l c →
      PausedTo e sig P gate inv j y l c → PausedTo e sig P gate inv j y k a

theorem PausedTo.retire {gate cur : Gate} (pre : PausedTo e sig P gate cur j y i x)
    (ng : ¬ gate j y)
    (edge : Edge e sig j y z o) (chk : P j y z o) (carry : Carries sig j y z) :
    PlanCost e sig P 1 i x (AtState (j+1) z) := by
  let inv : Assertion Bool := fun active =>
    if active then PausedTo e sig P gate cur j y else AtState (j+1) z
  let rank : Bool → Nat := fun active => if active then 1 else 0
  refine .segment (a := true) (Inv := inv) (G := gate)
    (Next := fun a b => a = true ∧ b = false) (Done := fun a => a = false)
    pre ?_ ?_ rank ?_ ?_ ?_
  · intro active k c h more ready
    cases active with
    | false => exact (more rfl).elim
    | true =>
      change PausedTo e sig P gate cur j y k c at h
      cases h with
      | here => exact ⟨false,_,_,⟨rfl,rfl⟩,edge,chk,⟨rfl,rfl⟩,carry⟩
      | more _ g _ _ _ => exact (ready g).elim
  · intro active k c h more wait
    cases active with
    | false => exact (more rfl).elim
    | true =>
      change PausedTo e sig P gate cur j y k c at h
      cases h with
      | here => exact (ng wait).elim
      | more _ _ det spent tail => exact ⟨_,_,det,tail,spent⟩
  · rintro _ _ ⟨rfl,rfl⟩
    rfl
  · rintro _ rfl
    rfl
  · rintro _ _ _ rfl h
    exact h

variable {A : Type} {Inv : Assertion A} {Next : A → A → Prop}
  {G : Gate} {Done : A → Prop} {a : A}

def CanRetire (e : PlatformEnv) (sig : SignalSchedule) (P : Check)
    (G : Gate) (inv : Gate) (i : Nat) (x : PlatformState) : Prop :=
  ∃ j y, PausedTo e sig P G inv j y i x ∧ inv j y ∧ ¬ G j y

theorem interrupted (init : Inv a i x) (more : ¬ Done a)
    (pause : Pauses e sig P G Inv Done) (blocked : ¬ CanRetire e sig P G (Inv a) i x) :
    PlanCost e sig P n i x (fun _ _ => False) := by
  let inv : Assertion Unit := fun _ k c => Inv a k c ∧ ¬ CanRetire e sig P G (Inv a) k c
  refine .segment (a := ()) (Inv := inv) (G := G)
    (Next := fun _ _ => False) (Done := fun _ => False)
    ⟨init,blocked⟩ ?_ ?_ (fun _ => n) (fun f => f.elim)
    (fun f => f.elim) (fun f => f.elim)
  · rintro _ k c ⟨h,no⟩ _ ng
    exact (no ⟨k,c,.here,h,ng⟩).elim
  · rintro _ k c ⟨h,no⟩ _ g
    obtain ⟨l,d,det,after,spent⟩ := pause h more g
    refine ⟨l,d,det,⟨after,?_⟩,spent⟩
    rintro ⟨t,u,tail,cur,ng⟩
    exact no ⟨t,u,.more h g det spent tail,cur,ng⟩

theorem append (first : PlanCost e sig P n i x (AtState j y))
    (second : PlanCost e sig P m j y S) : PlanCost e sig P (n+m) i x S := by
  apply first.bind
  rintro _ _ ⟨rfl,rfl⟩
  exact second

def Chosen (e : PlatformEnv) (sig : SignalSchedule) (P : Check)
    (n i : Nat) (x : PlatformState) (R : Post) : Prop :=
  PlanCost e sig P n i x (fun _ _ => False) ∨
    ∃ j y, R j y ∧ PlanCost e sig P n i x (AtState j y)

theorem Chosen.prepend (last : Chosen e sig P m j y R)
    (first : PlanCost e sig P n i x (AtState j y)) : Chosen e sig P (n+m) i x R := by
  rcases last with closed | ⟨t,c,post,tail⟩
  · exact .inl (append first closed)
  · exact .inr ⟨t,c,post,append first tail⟩

theorem chooseSegment (init : Inv a i x) (normal : Normal e sig P G Inv Next Done)
    (pause : Pauses e sig P G Inv Done) (rank : A → Nat)
    (down : ∀ {u v}, Next u v → rank u = rank v + 1)
    (zero : ∀ {u}, Done u → rank u = 0)
    (post : ∀ {u k c}, Done u → Inv u k c → R k c) :
    Chosen e sig P (rank a) i x R := by
  induction bound : rank a generalizing a i x with
  | zero =>
    by_cases done : Done a
    · exact .inr ⟨i,x,post done init,.here ⟨rfl,rfl⟩⟩
    by_cases can : CanRetire e sig P G (Inv a) i x
    · obtain ⟨_,_,_,cur,ng⟩ := can
      obtain ⟨_,_,_,mv,_⟩ := normal cur done ng
      have := down mv
      omega
    exact .inl (interrupted init done pause can)
  | succ m ih =>
    have more : ¬ Done a := fun done => by have := zero done; omega
    by_cases can : CanRetire e sig P G (Inv a) i x
    · obtain ⟨j,y,pre,cur,ng⟩ := can
      obtain ⟨u,z,o,mv,edge,chk,after,carry⟩ := normal cur more ng
      have hm : rank u = m := by have := down mv; omega
      have rest := ih after hm
      rw [show m+1 = 1+m by omega]
      exact rest.prepend (pre.retire ng edge chk carry)
    exact .inl (interrupted init more pause can)

theorem choose (p : PlanCost e sig P n i x R) : Chosen e sig P n i x R := by
  induction p with
  | here h => exact .inr ⟨_,_,h,.here ⟨rfl,rfl⟩⟩
  | segment init normal pause rank down zero post =>
    exact chooseSegment init normal pause rank down zero post
  | bind _ _ ih next =>
    rcases ih with closed | ⟨_,_,out,first⟩
    · exact .inl (closed.bind fun f => f.elim)
    · exact (next out).prepend first

theorem bindVariable (p : PlanCost e sig P n i x R)
    (next : ∀ {j y}, R j y → ∃ m, PlanCost e sig P m j y S) :
    ∃ m, PlanCost e sig P (n+m) i x S := by
  rcases choose p with closed | ⟨_,_,out,first⟩
  · exact ⟨0,closed.weaken fun f => f.elim⟩
  obtain ⟨m,tail⟩ := next out
  exact ⟨m,append first tail⟩

end Kernel.Proofs.Direct.RunGuardCold.Cost
