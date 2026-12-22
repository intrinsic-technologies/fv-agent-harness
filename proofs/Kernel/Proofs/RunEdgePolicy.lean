import Kernel.Proofs.GuaranteeReduction
import Kernel.Proofs.RunEdge

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b₀ b c d : PlatformState} {k : Nat} {o : StepObs} {t : BusCpu}
variable {I : Invariant}

structure RunRules (I : Invariant) : Prop where
  init : ∀ {w e b}, Booted pin w e b → ∀ sig, I w e sig b 0 b
  advance : ∀ {w e sig b₀ k b}, Resume.Boundary (RunPrefix I) w e sig b₀ k b →
    UserGap e (raiseSignal (sig k) b) ∨
      ∃ c o, Edge e sig k b c o ∧ RunEdge w e sig k b c o ∧ RunControl c ∧ I w e sig b₀ (k+1) c
namespace RunRules

theorem run (rules : RunRules I) : InductiveRun (RunPrefix I) := by
  refine ⟨fun hb sig => ⟨.zero _ _,rules.init hb sig⟩,?_⟩
  intro w e sig b₀ k b hb cov actual inv intact
  have cfg := inv.1.fold (fun _ x => x.nic.cfg = b₀.nic.cfg) rfl
    (fun _ _ _ _ prev step _ => step.timing.2.2.1.trans prev)
  rcases rules.advance ⟨hb,cov,actual,inv,intact,cfg⟩ with gap | ⟨c,o,step,chk,post,next⟩
  · exact .inl gap
  · obtain ⟨t,ht,rfl,rfl⟩ := retired_iff.mp step
    exact .inr ⟨t,ht,chk.preserved hb cfg ht post,
      fun ker => ⟨(chk.safe ker).1,ht.safeRing (chk.safe ker)⟩,
      inv.1.snoc step chk,next⟩

theorem checked (rules : RunRules I) (hb : Booted pin w e b₀)
    (cov : CoveredPrefix e sig b₀ k) (actual : traceWith e sig b₀ k = b)
    (edge : Edge e sig k b c o) : RunEdge w e sig k b c o := by
  obtain ⟨covered,atC,obs⟩ := edge.actual actual cov
  have path := (rules.run.atBoundary hb covered).1.1
  have check := (path.traced (b₀ := b₀) rfl covered_zero).2.2 k
    (Nat.zero_le _) (Nat.lt_succ_self _)
  rw [actual,atC,obs] at check
  exact check

theorem returns (rules : RunRules I) : Resume.LocalReturns (RunPrefix I) := by
  intro w e sig b₀ k b c o atB edge
  exact (rules.checked atB.boot atB.covered atB.atIndex edge).round

theorem io (rules : RunRules I) : GuaranteeReduction.PrivilegedIO (RunPrefix I) := by
  intro w e sig b₀ k b c o atB _ edge
  have h := rules.checked atB.boot atB.covered atB.state edge
  exact ⟨h.ports,h.bar⟩
end RunRules
end Kernel.Proofs.Direct
