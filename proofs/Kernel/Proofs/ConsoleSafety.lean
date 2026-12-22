import Kernel.Proofs.ConsoleSafetyStep
import Kernel.Proofs.LiveSamplePlan
import Kernel.Proofs.Security

namespace Kernel.Proofs.Direct.Console
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {d : Destination} {w : InitialWorld} {e : PlatformEnv}
  {state : TraceStates} {obs : TraceEvents} {i j k n : Nat}
  {report rest batch : List Uart.Write} {u : Uart.Write}

variable {sig : SignalSchedule} {b₀ b a c : PlatformState} {o : StepObs} {mask : UInt8}
  {P : Check} {art : KernelArtifact} {G I : Invariant}

theorem Poll.atTrace (h : Poll e a c mask) (tr : Live.AtTrace e sig b₀ k a c o)
    (quiet : o.uartWrites = []) :
    uartReadyFor e (traceWith e sig b₀) (obsWith e sig b₀) (k+1) mask := by
  rw [tr.state,tr.stateNext] at h
  rw [tr.observed] at quiet
  exact h.next quiet

theorem Silent.ofSpan (path : Span e sig P i b n c) (start : traceWith e sig b₀ i = b)
    (cov : CoveredPrefix e sig b₀ i)
    (quiet : ∀ {k x y o}, Edge e sig k x y o → P k x y o → o.uartWrites = []) :
    i ≤ n ∧ Silent (obsWith e sig b₀) i n := by
  have silent := path.map (Q := fun _ _ _ o => o.uartWrites = [])
    (fun _ _ _ _ edge ok => quiet edge ok)
  exact ⟨path.fold (fun j _ => i ≤ j) (Nat.le_refl _)
    (fun _ _ _ _ le _ _ => Nat.le_succ_of_le le), (silent.traced start cov).2.2⟩

theorem edge_of_write (ne : (obsWith e sig b k).uartWrites ≠ []) :
    Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) := by
  apply next_actual
  unfold obsWith obsAtRun at ne
  cases step : transition ⟨e,sig⟩ k (stateAt ⟨e,sig⟩ b k) with
  | next c o => exact ⟨c,o,step⟩
  | halted _ | failed _ _ =>
    rw [step] at ne
    exact (ne rfl).elim

theorem Checked.ofEdge
    (retire : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      Checked d w e (traceWith e sig b) (obsWith e sig b) k) :
    Checked d w e (traceWith e sig b) (obsWith e sig b) k :=
  fun ne => retire (edge_of_write ne) ne

end Kernel.Proofs.Direct.Console
