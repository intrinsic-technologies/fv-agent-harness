import Kernel.Proofs.ResumeEvents

namespace Kernel.Proofs.Direct.Resume
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

universe u
variable {A : Type u} {e : PlatformEnv} {sig : SignalSchedule}
variable {P : Check} {i j k n : Nat} {b c x : PlatformState} {a a' : A}
variable {Inv : Assertion A} {G : Gate} {Next : A → A → Prop} {Done : A → Prop}

def Advances (e : PlatformEnv) (sig : SignalSchedule) (P : Check)
    (G : Gate) (Inv : Assertion A) (Next : A → A → Prop) (Done : A → Prop)
    (bound : A → Nat → PlatformState → Nat) : Prop :=
  ∀ {a i b}, Inv a i b → ¬ Done a →
    ∃ a' j c, Hop e sig P G Inv Next a i b a' j c ∧ bound a' j c ≤ bound a i b

theorem Advances.through {bound : A → Nat → PlatformState → Nat}
    (run : Advances e sig P G Inv Next Done bound) (init : Inv a i b) (horizon : Nat) :
    ∃ a' j c, Lift e sig P G Inv Next a i b a' j c ∧
      bound a' j c ≤ bound a i b ∧ (Done a' ∨ horizon ≤ j) := by
  induction horizon with
  | zero => exact ⟨_,_,_,.zero init,Nat.le_refl _,.inr (Nat.zero_le _)⟩
  | succ k ih =>
    obtain ⟨m,n,y,pre,le,stop⟩ := ih
    by_cases done : Done m
    · exact ⟨_,_,_,pre,le,.inl done⟩
    obtain ⟨l,p,z,step,le'⟩ := run pre.finish done
    exact ⟨_,_,_,pre.snoc step,Nat.le_trans le' le,
      .inr (Nat.lt_of_le_of_lt (stop.resolve_left done) step.lt)⟩

theorem completeBy {cost : A → Nat → PlatformState → Nat}
    (run : Advances e sig P G Inv Next Done (fun a i b => i + cost a i b))
    (init : Inv a i b) :
    ∃ a' j c, Lift e sig P G Inv Next a i b a' j c ∧ Done a' ∧
      j + cost a' j c ≤ i + cost a i b := by
  obtain ⟨m,n,y,path,le,done⟩ := run.through init (i + cost a i b + 1)
  refine ⟨_,_,_,path,?_,le⟩
  exact done.resolve_right (by omega)

def Normal (e : PlatformEnv) (sig : SignalSchedule) (P : Check)
    (G : Gate) (Inv : Assertion A) (Next : A → A → Prop) (Done : A → Prop) : Prop :=
  ∀ {a i b}, Inv a i b → ¬ Done a → ¬ G i b →
    ∃ a' c o, Next a a' ∧ Edge e sig i b c o ∧ P i b c o ∧
      Inv a' (i+1) c ∧ Carries sig i b c

def Pauses (e : PlatformEnv) (sig : SignalSchedule) (P : Check)
    (G : Gate) (Inv : Assertion A) (Done : A → Prop) : Prop :=
  ∀ {a i b}, Inv a i b → ¬ Done a → G i b →
    ∃ j c, Detour e sig P i b j c ∧ Inv a j c ∧ Consumes sig i b j c

theorem through (normal : Normal e sig P G Inv Next Done)
    (pause : Pauses e sig P G Inv Done) (init : Inv a i b) (horizon : Nat) :
    ∃ a' j c, Lift e sig P G Inv Next a i b a' j c ∧ (Done a' ∨ horizon ≤ j) := by
  have run : Advances e sig P G Inv Next Done (fun _ _ _ => 0) := by
    intro m n y inv more
    by_cases g : G n y
    · obtain ⟨_,_,det,inv',_⟩ := pause inv more g
      exact ⟨_,_,_,.pause g det inv',Nat.le_refl _⟩
    · obtain ⟨_,_,_,mv,edge,chk,inv',_⟩ := normal inv more g
      exact ⟨_,_,_,.normal g mv edge chk inv',Nat.le_refl _⟩
  obtain ⟨_,_,_,path,_,last⟩ := run.through init horizon
  exact ⟨_,_,_,path,last⟩

def cost (sig : SignalSchedule) (n : Nat) (rank : A → Nat) (a : A)
    (i : Nat) (b : PlatformState) : Nat :=
  rank a + 2 * budget sig n i b

theorem advances (normal : Normal e sig P G Inv Next Done)
    (pause : Pauses e sig P G Inv Done) (rank : A → Nat)
    (down : ∀ {a a'}, Next a a' → rank a' < rank a) (stop : Ceases sig n) :
    Advances e sig P G Inv Next Done (fun a i b => i + cost sig n rank a i b) := by
  intro m k y inv more
  by_cases g : G k y
  · obtain ⟨j,c,det,inv',spent⟩ := pause inv more g
    refine ⟨_,_,_,.pause g det inv',?_⟩
    have := spent.decrease stop det.lt
    have := det.length
    dsimp only [cost]
    omega
  · obtain ⟨l,c,o,mv,edge,chk,inv',carry⟩ := normal inv more g
    refine ⟨_,_,_,.normal g mv edge chk inv',?_⟩
    have := carry.nonincrease stop
    have := down mv
    dsimp only [cost]
    omega

theorem complete (normal : Normal e sig P G Inv Next Done)
    (pause : Pauses e sig P G Inv Done) (rank : A → Nat)
    (down : ∀ {a a'}, Next a a' → rank a' < rank a)
    (stop : Ceases sig n) (init : Inv a i b) :
    ∃ a' j c, Lift e sig P G Inv Next a i b a' j c ∧ Done a' ∧
      j + cost sig n rank a' j c ≤ i + cost sig n rank a i b :=
  completeBy (e := e) (sig := sig) (P := P) (G := G) (Inv := Inv) (Next := Next)
    (Done := Done) (cost := cost sig n rank)
    (advances (e := e) (sig := sig) (P := P) (G := G) (Inv := Inv) (Next := Next)
      (Done := Done) normal pause rank down stop) init

end Kernel.Proofs.Direct.Resume
