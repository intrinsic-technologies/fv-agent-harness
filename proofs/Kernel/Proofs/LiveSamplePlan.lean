import Kernel.Proofs.PlanCost

namespace Kernel.Proofs.Direct.Live
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {e : PlatformEnv} {sig : SignalSchedule} {P : Check}
variable {i k : Nat} {b b₀ a c : PlatformState} {o : StepObs}

theorem single {I R : Resume.Post} {G : Resume.Gate} (start : I i b)
    (step : ∀ {k a}, i ≤ k → Span e sig P i b k a → I k a → ¬ G k a →
      ∃ c o, Edge e sig k a c o ∧ P k a c o ∧ R (k+1) c ∧ Resume.Carries sig k a c)
    (interrupt : ∀ {k a}, i ≤ k → Span e sig P i b k a → I k a → G k a →
      ∃ j c, Resume.Detour e sig P k a j c ∧ I j c ∧ Resume.Consumes sig k a j c) :
    Resume.PlanCost e sig P 1 i b R := by
  let cursor : Resume.Assertion Nat := fun n k a =>
    (n = 1 ∧ i ≤ k ∧ Span e sig P i b k a ∧ I k a) ∨ (n = 0 ∧ R k a)
  have init : cursor 1 i b := .inl ⟨rfl,Nat.le_refl _,.zero _ _,start⟩
  refine .segment (G := G) (Inv := cursor) (Next := fun n m => n = m+1)
    (Done := fun n => n = 0) init ?_ ?_ id (fun mv => mv) (fun done => done) ?_
  · rintro n k a (⟨rfl,le,path,h⟩ | ⟨done,_⟩) more blocked
    · obtain ⟨c,o,edge,chk,post,carry⟩ := step le path h blocked
      exact ⟨0,c,o,rfl,edge,chk,.inr ⟨rfl,post⟩,carry⟩
    · exact (more done).elim
  · rintro n k a (⟨rfl,le,path,h⟩ | ⟨done,_⟩) more go
    · obtain ⟨j,c,det,hc,consumes⟩ := interrupt le path h go
      exact ⟨j,c,det,.inl ⟨rfl,Nat.le_trans le (Nat.le_of_lt det.lt),path.trans det.span,hc⟩,consumes⟩
    · exact (more done).elim
  · rintro _ _ _ rfl (⟨bad,_⟩ | ⟨_,post⟩)
    · cases bad
    · exact post

structure AtTrace (e : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  covered : CoveredPrefix e sig b₀ k
  state : a = traceWith e sig b₀ k
  observed : o = obsWith e sig b₀ k
  index : a.stepNum = k
  clock : a.tsc = e.clock.sample k
  coveredNext : CoveredPrefix e sig b₀ (k+1)
  stateNext : c = traceWith e sig b₀ (k+1)
  indexNext : c.stepNum = k+1
  clockNext : c.tsc = e.clock.sample (k+1)

theorem AtTrace.ofSpan (path : Span e sig P i b k a) (edge : Edge e sig k a c o)
    (atI : traceWith e sig b₀ i = b) (cov : CoveredPrefix e sig b₀ i)
    (index : b.stepNum = i) (clock : b.tsc = e.clock.sample i) :
    AtTrace e sig b₀ k a c o := by
  obtain ⟨covered,atK,_⟩ := path.traced atI cov
  obtain ⟨coveredNext,next,obs⟩ := edge.actual atK covered
  have now := path.fold (fun j x => x.stepNum = j ∧ x.tsc = e.clock.sample j)
    ⟨index,clock⟩ (fun _ _ _ _ h move _ => move.clock h.1 h.2)
  have later := edge.clock now.1 now.2
  exact ⟨covered,atK.symm,obs.symm,now.1,now.2,coveredNext,next.symm,later.1,later.2⟩

end Kernel.Proofs.Direct.Live
