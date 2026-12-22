import Kernel.Proofs.PrefixPlanBasic

namespace Kernel.Proofs.Direct.Resume
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {e : PlatformEnv} {sig : SignalSchedule} {P : Check} {R : Post}
variable {i n p : Nat} {b x : PlatformState}

namespace PrefixPlan

theorem loop (I : Post) (start : I i b)
    (body : ∀ {i b}, I i b → PrefixPlan e sig P i b
      (fun j c => R j c ∨ (i < j ∧ I j c))) :
    PrefixPlan e sig P i b R := by
  intro k le
  obtain ⟨fuel,bound⟩ : ∃ fuel, k ≤ i + fuel := ⟨k,Nat.le_add_left _ _⟩
  induction fuel generalizing i b with
  | zero =>
    have eq : i = k := Nat.le_antisymm le bound
    subst k
    exact .inr ⟨b,.zero _ _⟩
  | succ fuel ih =>
    rcases body start k le with ⟨j,c,pre,hj,result⟩ | path
    · rcases result with done | ⟨lt,next⟩
      · exact .inl ⟨j,c,pre,hj,done⟩
      · have left : k ≤ j + fuel := by omega
        rcases ih (i := j) (b := c) next hj left with ⟨l,d,tail,hl,done⟩ | ⟨d,tail⟩
        · exact .inl ⟨l,d,pre.trans tail,hl,done⟩
        · exact .inr ⟨d,pre.trans tail⟩
    · exact .inr path

universe u

end PrefixPlan

end Kernel.Proofs.Direct.Resume
