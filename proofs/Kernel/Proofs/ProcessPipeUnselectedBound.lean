import Kernel.Proofs.ProcessPipeUnselectedContract
import Kernel.Proofs.ProcessPipeCallOnce
import Kernel.Proofs.ProcessLaunch
import Kernel.Proofs.ProcessRings

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {s : TraceStates} {b a : PlatformState} {k j t l m : Nat} {i : Slot}
  {wr dir : Bool} {xs : List UInt8} {p : Rings.Pipe} {P : Check} {Q : Resume.Post}

theorem bootAtCommit (initial : Transport.initialTopology link s k)
    (first : FirstUser s k) (lo : k ≤ j) (hi : j ≤ t) (event : Commit s k t p wr xs) :
    Transport.bootPipe link s j p.val := by
  refine ⟨p.isLt,k,lo,first,?_⟩
  intro r kr rj
  rcases Nat.eq_or_lt_of_le kr with eq | lt
  · subst r
    exact (initial.2.2.2.2.1 p).1
  obtain ⟨n,eq⟩ : ∃ n, r = k+(n+1) := ⟨r-k-1,by omega⟩
  have alive : Rings.live s k p (n+1) := ProcessRings.live_mono (by omega) (changed event.2).1
  have sample : Rings.allocated s (k+(n+1)) p = true := alive.2
  have addr : Rings.base p = Transport.pipeAddr link p.val := by
    unfold Rings.base Transport.pipeAddr
    rw [Nat.mul_comm]
  rw [Rings.allocated,← eq,addr] at sample
  exact beq_iff_eq.mp sample

variable [Kernel.Proofs.NetworkConfig]

theorem scalarNoCommit {u : Nat} {c : PlatformState} (sim : Refinement.Match e sig b)
    (initial : Transport.initialTopology link (traceWith e sig b) k)
    (first : FirstUser (traceWith e sig b) k) (kj : k ≤ j) (ju : j ≤ u)
    (cov : CoveredPrefix e sig b l) (actual : traceWith e sig b u = a)
    (other : ∀ q, selected a.cpu.external i a.cpu.GPR[6] q dir →
      ¬ Transport.bootPipe link (traceWith e sig b) j q.val)
    (path : Span e sig P u a l c)
    (step : ∀ {v x y o}, P v x y o → ScalarEdge w e sig a i dir v x y o) :
    ∀ v, u ≤ v → v < l → ∀ q wr ys, ¬ Commit (traceWith e sig b) k v q wr ys := by
  intro v lo hi q wr ys event
  have pre := cov.mono (Nat.le_trans lo (Nat.le_of_lt hi))
  have start := (sim.state pre).symm.trans actual
  have edge := step ((path.traced start (sim.covered.mp pre)).2.2 v lo hi)
  have hit := edge.2 _ (sim.state (cov.mono (Nat.le_of_lt hi))) (sim.state (cov.mono hi))
    q (commitChanged event)
  exact other q hit (bootAtCommit initial first kj (Nat.le_trans ju lo) event)

theorem scalarBeforeCommit (sim : Refinement.Match e sig b)
    (cov : CoveredPrefix e sig b (t+1)) (actual : traceWith e sig b j = a) (le : j ≤ t)
    (event : Commit (traceWith e sig b) k t p wr xs)
    (other : ¬ selected a.cpu.external i a.cpu.GPR[6] p dir)
    (plan : Resume.PlanCost e sig P m j a Q)
    (step : ∀ {v x y o}, P v x y o → ScalarEdge w e sig a i dir v x y o) :
    ∃ r, j+m ≤ r ∧ r ≤ t ∧ Span e sig P j a r (traceWith e sig b r) ∧
      Q r (traceWith e sig b r) := by
  have pre := cov.mono (Nat.le_succ_of_le le)
  have start := (sim.state pre).symm.trans actual
  have bound {r c} (path : Span e sig P j a r c) : r ≤ t := by
    apply Nat.le_of_not_lt
    intro hit
    have edge := step ((path.traced start (sim.covered.mp pre)).2.2 t le hit)
    exact other (edge.2 _ (sim.state (cov.mono (Nat.le_succ t))) (sim.state cov) p
      (commitChanged event))
  rcases plan.until (Nat.le_succ_of_le le) with ⟨r,c,path,lo,hi,out⟩ | ⟨c,path⟩
  · have eq := (sim.state (cov.mono hi)).trans (path.traced start (sim.covered.mp pre)).2.1
    exact ⟨r,lo,bound path,by rw [eq]; exact path,by rw [eq]; exact out⟩
  exact (Nat.not_succ_le_self _ (bound path)).elim

end Kernel.Proofs.Direct.ProcessPipeCall
