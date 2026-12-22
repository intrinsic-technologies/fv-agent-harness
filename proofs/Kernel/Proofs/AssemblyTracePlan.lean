import Kernel.Proofs.PlanCost

namespace Kernel.Proofs.Direct.Resume
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {e : PlatformEnv} {sig : SignalSchedule} {P Q : Check}
  {i j n : Nat} {b c b₀ : PlatformState} {H R : Post}

theorem Detour.mapState (det : Detour e sig P i b j c) (init : H i b)
    (step : ∀ {k a d o}, Edge e sig k a d o → P k a d o → H k a →
      Q k a d o ∧ H (k+1) d) : Detour e sig Q i b j c ∧ H j c := by
  cases det with
  | one edge chk =>
    obtain ⟨out,done⟩ := step edge chk init
    exact ⟨.one edge out,done⟩
  | two edge chk ret last =>
    obtain ⟨enter,mid⟩ := step edge chk init
    obtain ⟨leave,done⟩ := step ret last mid
    exact ⟨.two edge enter ret leave,done⟩

theorem PlanCost.mapState (path : PlanCost e sig P n i b R) (init : H i b)
    (step : ∀ {k a d o}, Edge e sig k a d o → P k a d o → H k a →
      Q k a d o ∧ H (k+1) d) :
    PlanCost e sig Q n i b (fun j c => R j c ∧ H j c) := by
  revert init
  induction path with
  | here result => exact fun h => .here ⟨result,h⟩
  | @segment A G Inv Next Done a i b R start normal pause rank down zero post =>
    intro pre
    let both : Assertion A := fun cur t x => Inv cur t x ∧ H t x
    refine .segment (G := G) (Inv := both) (Next := Next) (Done := Done)
      ⟨start,pre⟩ ?_ ?_ rank down zero (fun done h => ⟨post done h.1,h.2⟩)
    · rintro x k y ⟨h,cur⟩ more block
      obtain ⟨z,d,o,mv,edge,chk,fwd,carry⟩ := normal h more block
      obtain ⟨out,last⟩ := step edge chk cur
      exact ⟨z,d,o,mv,edge,out,⟨fwd,last⟩,carry⟩
    · rintro x k y ⟨h,cur⟩ more go
      obtain ⟨l,d,det,fwd,spent⟩ := pause h more go
      obtain ⟨out,last⟩ := det.mapState cur step
      exact ⟨l,d,out,⟨fwd,last⟩,spent⟩
  | bind _ _ ih cont =>
    intro pre
    exact (ih pre).bind fun h => cont h.1 h.2

theorem PlanCost.onTrace (path : PlanCost e sig P n i b R)
    (atI : traceWith e sig b₀ i = b) (cov : CoveredPrefix e sig b₀ i) (init : H i b)
    (step : ∀ {k a d o}, Edge e sig k a d o → P k a d o →
      traceWith e sig b₀ k = a → CoveredPrefix e sig b₀ k → H k a →
      Q k a d o ∧ H (k+1) d) :
    PlanCost e sig Q n i b (fun j c => R j c ∧ traceWith e sig b₀ j = c ∧
      CoveredPrefix e sig b₀ j ∧ H j c) := by
  refine path.mapState (H := fun k a => traceWith e sig b₀ k = a ∧
    CoveredPrefix e sig b₀ k ∧ H k a) ⟨atI,cov,init⟩ ?_
  rintro k a d o edge chk ⟨actual,covered,cur⟩
  obtain ⟨out,last⟩ := step edge chk actual covered cur
  obtain ⟨next,eq,_⟩ := edge.actual actual covered
  exact ⟨out,eq,next,last⟩

end Kernel.Proofs.Direct.Resume
