import Kernel.Proofs.PlanCost

namespace Kernel.Proofs.Direct.Resume
open X86 X86.Helpers X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {e : PlatformEnv} {sig : SignalSchedule} {P : Check}
variable {i j n m : Nat} {b c : PlatformState} {R S : Post}

theorem PlanCost.history (path : PlanCost e sig P n i b R) :
    PlanCost e sig P n i b (fun j c => Span e sig P i b j c ∧ i+n ≤ j ∧ R j c) := by
  induction path with
  | here r => exact .here ⟨.zero _ _,Nat.le_refl _,r⟩
  | @segment A G Inv Next Done a i b R init normal pause rank down zero post =>
    let full : Assertion A := fun a' j c =>
      Span e sig P i b j c ∧ i + rank a ≤ j + rank a' ∧ Inv a' j c
    have start : full a i b := ⟨.zero _ _,Nat.le_refl _,init⟩
    refine .segment (G := G) (Next := Next) (Done := Done)
      start ?_ ?_ rank down zero ?_
    · rintro x k y ⟨pre,lo,h⟩ more ng
      obtain ⟨z,d,o,mv,edge,chk,fwd,carry⟩ := normal h more ng
      have := down mv
      exact ⟨z,d,o,mv,edge,chk,⟨pre.snoc edge chk,by omega,fwd⟩,carry⟩
    · rintro x k y ⟨pre,lo,h⟩ more go
      obtain ⟨j,c,det,fwd,spent⟩ := pause h more go
      have := det.lt
      exact ⟨_,_,det,⟨pre.trans det.span,by omega,fwd⟩,spent⟩
    · rintro x k y done ⟨pre,lo,h⟩
      rw [zero done,Nat.add_zero] at lo
      exact ⟨pre,lo,post done h⟩
  | bind _ _ ih next =>
    apply ih.bind
    rintro k y ⟨pre,lo,h⟩
    apply (next h).weaken
    rintro j c ⟨seg,lo',r⟩
    exact ⟨pre.trans seg,by omega,r⟩

end Kernel.Proofs.Direct.Resume
