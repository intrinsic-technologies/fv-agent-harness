import Kernel.Proofs.NicExecPrePostSpan
import Kernel.Proofs.ResumePlan

namespace Kernel.Proofs.Direct.NicExec
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {e : PlatformEnv} {sig : SignalSchedule} {P : Check} {R : Resume.Post}
  {b x y : PlatformState} {k j : Nat}

private theorem coverDetour (pre : BeforePost e sig b k x) (det : Resume.Detour e sig P k x j y)
    (guard : ∀ {i a c o}, P i a c o → CommandEdge e sig i a c o) :
    Resume.Detour e sig (fun i a c o => P i a c o ∧ RunIngress.BootFrame e sig i a c o) k x j y ∧
      BeforePost e sig b j y := by
  cases det with
  | one step q =>
    exact ⟨.one step ⟨q,pre.inputs step (guard q)⟩,(pre.edge step (guard q)).1⟩
  | two step q ret reply =>
    have mid := (pre.edge step (guard q)).1
    exact ⟨.two step ⟨q,pre.inputs step (guard q)⟩ ret ⟨reply,mid.inputs ret (guard reply)⟩,
      (mid.edge ret (guard reply)).1⟩

theorem BeforePost.coverPlan (pre : BeforePost e sig b k x) (path : Resume.Plan e sig P k x R)
    (guard : ∀ {i a c o}, P i a c o → CommandEdge e sig i a c o) :
    Resume.Plan e sig (fun i a c o => P i a c o ∧ RunIngress.BootFrame e sig i a c o) k x
      (fun l z => R l z ∧ BeforePost e sig b l z) := by
  revert pre
  induction path with
  | here result => exact fun current => .here ⟨result,current⟩
  | @segment A G Inv Next Done a i v Q init normal pause rank down post =>
    intro current
    let both : Resume.Assertion A := fun u l z => Inv u l z ∧ BeforePost e sig b l z
    refine .segment (G := G) (Inv := both) (Next := Next) (Done := Done)
      ⟨init,current⟩ ?_ ?_ rank down ?_
    · rintro u l z ⟨inv,prior⟩ more clear
      obtain ⟨u',d,o,mv,edge,q,fwd,carry⟩ := normal inv more clear
      exact ⟨u',d,o,mv,edge,⟨q,prior.inputs edge (guard q)⟩,
        ⟨fwd,(prior.edge edge (guard q)).1⟩,carry⟩
    · rintro u l z ⟨inv,prior⟩ more go
      obtain ⟨n,d,det,fwd,spent⟩ := pause inv more go
      obtain ⟨checked,after⟩ := coverDetour prior det guard
      exact ⟨n,d,checked,⟨fwd,after⟩,spent⟩
    · exact fun done h => ⟨post done h.1,h.2⟩
  | bind _ _ ih next =>
    intro current
    exact (ih current).bind fun h => next h.1 h.2

end Kernel.Proofs.Direct.NicExec
