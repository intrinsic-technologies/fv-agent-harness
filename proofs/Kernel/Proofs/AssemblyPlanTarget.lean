import Kernel.Proofs.AssemblyTracePlan

namespace Kernel.Proofs.Direct.Resume
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {e : PlatformEnv} {sig : SignalSchedule} {P Q : Check}
  {i n : Nat} {b : PlatformState} {R : Post}

def Target (P : Check) (R : Post) : Post := fun j c => R j c ∨ ∃ d o, P j c d o

theorem segmentTarget {A : Type} {G : Gate} {Inv : Assertion A} {Next : A → A → Prop}
    {Done : A → Prop} {a : A}
    (normal : Normal e sig P G Inv Next Done) (pause : Pauses e sig P G Inv Done)
    (post : ∀ {x j c}, Done x → Inv x j c → R j c) (h : Inv a i b) : Target P R i b := by
  by_cases done : Done a
  · exact .inl (post done h)
  right
  by_cases go : G i b
  · obtain ⟨_,_,trip,_⟩ := pause h done go
    cases trip with
    | one _ s | two _ s _ _ => exact ⟨_,_,s⟩
  obtain ⟨_,_,_,_,_,s,_⟩ := normal h done go
  exact ⟨_,_,s⟩

theorem PlanCost.target (path : PlanCost e sig P n i b R) : Target P R i b := by
  induction path with
  | here result => exact .inl result
  | @segment A G Inv Next Done a i b R init normal pause _ _ _ post =>
    exact @segmentTarget e sig P i b R A G Inv Next Done a normal pause post init
  | bind _ _ ih next =>
    rcases ih with last | edge
    · exact next last
    · exact .inr edge

theorem PlanCost.mapTarget (path : PlanCost e sig P n i b R)
    (f : ∀ {k x y o}, Edge e sig k x y o → P k x y o → Target P R (k+1) y → Q k x y o) :
    PlanCost e sig Q n i b R := by
  induction path with
  | here result => exact .here result
  | @segment A G Inv Next Done a i b R start normal pause rank down zero post =>
    refine .segment (G := G) (Inv := Inv) (Next := Next) (Done := Done)
      start ?_ ?_ rank down zero post
    · intro x k y h more block
      obtain ⟨z,d,o,mv,edge,chk,forward,carry⟩ := normal h more block
      exact ⟨z,d,o,mv,edge,f edge chk (@segmentTarget e sig P _ _ R A G Inv Next Done _ normal pause post forward),forward,carry⟩
    · intro x k y h more go
      obtain ⟨l,d,det,forward,spent⟩ := pause h more go
      refine ⟨l,d,?_,forward,spent⟩
      have last := @segmentTarget e sig P _ _ R A G Inv Next Done _ normal pause post forward
      cases det with
      | one edge chk => exact .one edge (f edge chk last)
      | two edge chk leave ret =>
        exact .two edge (f edge chk (.inr ⟨_,_,ret⟩)) leave (f leave ret last)
  | bind _ next ih cont =>
    refine (ih ?_).bind fun h => cont h f
    intro k x y o edge hit out
    apply f edge hit
    rcases out with done | more
    · exact (next done).target
    · exact .inr more

end Kernel.Proofs.Direct.Resume
