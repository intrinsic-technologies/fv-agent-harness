import Kernel.Proofs.ProcessPipeVisitSilent
import Kernel.Proofs.ProcessPipeVisitTrace
import Kernel.Proofs.BlockedOriginUserSpec

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVisit
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Checked.Execution
open PipeRetry ProcessSwitch
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

theorem visitThrough (users : UserHistory) (carry : FreshCarries)
    (scalars : FreshBound (fun n => n < 2)) (vectors : FreshBound (fun n => n = 2 ∨ n = 3))
    (other : OtherBound) (scan : ApproachThrough) : VisitThrough := by
  intro w e sig b k t p wr xs L boot
  dsimp only
  intro first cov lt event
  obtain ⟨j,v,visit⟩ := commitVisits boot first (cov.mono lt) event
  have jt := visit.order.2
  have sim := ProcessBoundary.replay (sig := sig) boot
  have pre := cov.mono (by omega : j ≤ L)
  have user := visit.user.1
  rw [sim.state pre] at user
  have old := users boot (sim.covered.mp pre) user
  have gap : Inside e sig b (j+1) t := by
    refine ⟨jt,?_⟩
    intro r lo hi
    rw [← sim.state (cov.mono (by omega : r ≤ L))]
    exact visit.inside r lo hi
  have interior : BlockFrame.Interior (traceWith e sig b) j t :=
    fun r lo hi => gap.2 r lo (Nat.le_of_lt hi)
  have bound : PipeRetry.Bound e sig b t :=
    .change first (cov.mono lt) event (gap.2 t jt (Nat.le_refl _))
  have finish (out : AtSource e sig b v j t ∨ ∃ d y, j < d ∧ d ≤ t ∧
      Approach w e sig b d y ∧ NewOrCarried w e sig b v j d y) :
      AttributedThrough (Execution.traceWith e sig b) k t p wr xs L := by
    rcases out with source | ⟨d,y,lo,hi,reached,step⟩
    · obtain ⟨issuer,once⟩ := source.2 k p wr xs first event
      exact ⟨v,j,issuer,fun num => ⟨(once num).1,(once num).2 L lt cov⟩⟩
    exact scan reached (carry step old) (gap.later lo hi) first cov lt event
  have unrelated (skip : 4 ≤ nr (traceWith e sig b) j ∨
      UserRun.AtTrap w sig (j+1) v (traceWith e sig b (j+1))) :
      AttributedThrough (Execution.traceWith e sig b) k t p wr xs L := by
    obtain ⟨d,y,lo,hi,reached,peers⟩ := other visit.entry skip jt interior bound
    exact finish (.inr ⟨d,y,lo,hi,reached,fun i blocked => .inr (peers i blocked)⟩)
  rcases visit.entry.2 with ⟨n,ip,call⟩ | fault
  · by_cases small : nr (traceWith e sig b) j < 2
    · exact finish (scalars visit.entry.1 call small jt interior bound)
    by_cases big : 4 ≤ nr (traceWith e sig b) j
    · exact unrelated (.inl big)
    exact finish (vectors visit.entry.1 call (by omega) jt interior bound)
  exact unrelated (.inr fault)

end Kernel.Proofs.Direct.ProcessPipeVisit
