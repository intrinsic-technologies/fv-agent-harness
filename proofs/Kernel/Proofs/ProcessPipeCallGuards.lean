import Kernel.Proofs.ProcessPipeCallScalar
import Kernel.Proofs.AssemblyTransport

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat}
local notation "run" => traceWith e sig b

theorem rowsOfStep {t : Nat}
    (boot : Booted pin w e b) (sim : Refinement.Match e sig b)
    (first : FirstUser run k) (lo : k ≤ t) (cov : CoveredPrefix e sig b (t+1))
    (step : Booted pin w e b → Checked.FirstUser (Checked.Execution.traceWith e sig b) k →
      k ≤ t → Checked.Execution.CoveredPrefix e sig b (t+1) → NetRun.GuardStep w e sig b t) :
    SlotModel.SysTransition.RowsAt e sig b t := by
  have agree : ∀ t ≤ k, run t = Checked.Execution.traceWith e sig b t :=
    fun _ h => sim.state (cov.mono (by omega))
  have start : Checked.FirstUser (Checked.Execution.traceWith e sig b) k := by
    refine ⟨?_,fun j lt => ?_⟩
    · rw [← agree k (Nat.le_refl k)]
      exact first.1
    rw [← agree j (Nat.le_of_lt lt)]
    exact first.2 j lt
  exact (step boot start lo (sim.covered.mp cov)).rows

end Kernel.Proofs.Direct.ProcessPipeCall
