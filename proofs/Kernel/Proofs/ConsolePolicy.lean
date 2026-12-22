import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.Checked.BootConsole
import Kernel.Proofs.ConsoleSafety
import Kernel.Proofs.KernelImage
import Kernel.Proofs.RunConclusions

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

structure Rule (art : KernelArtifact) (d : Destination) (G : Invariant) : Prop where
  init : ∀ {w e b}, Booted art w e b → ∀ sig, G w e sig b 0 b
  step : ∀ {w e sig b k}, Booted art w e b → CoveredPrefix e sig b (k+1) →
    G w e sig b k (traceWith e sig b k) →
    Approved d w e (traceWith e sig b) (obsWith e sig b) k →
    G w e sig b (k+1) (traceWith e sig b (k+1)) ∧
      (Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
        Checked d w e (traceWith e sig b) (obsWith e sig b) k)

theorem Rule.atBoundary (rule : Rule art d G) (hb : Booted art w e b)
    (cov : CoveredPrefix e sig b n) :
    G w e sig b n (traceWith e sig b n) ∧
      Approved d w e (traceWith e sig b) (obsWith e sig b) n := by
  induction n with
  | zero => exact ⟨rule.init hb sig,.zero⟩
  | succ k ih =>
    obtain ⟨g,pre⟩ := ih (cov.mono (Nat.le_succ k))
    obtain ⟨next,edge⟩ := rule.step hb cov g pre
    exact ⟨next,(Checked.ofEdge edge).advance pre⟩

theorem Rule.console (rule : Rule art d G) (hb : Booted art w e b)
    (cov : CoveredPrefix e sig b n) :
    BootConsoleStep d w e (traceWith e sig b) (obsWith e sig b) n
      (CoveredPrefix e sig b (n+1)) := by
  obtain ⟨g,pre⟩ := rule.atBoundary hb cov
  exact pre.checkedStep fun next => Checked.ofEdge (rule.step hb next g pre).2

theorem Rule.policy (rule : Rule art d G) (image : KernelImage art d) :
    Kernel.Proofs.Checked.BootConsolePolicy art d :=
  ⟨image,fun _ _ _ hb _ _ cov => rule.console hb cov⟩

variable [Kernel.Proofs.NetworkConfig]

theorem Rule.consolePolicy (rule : Rule pin Kernel.Proofs.selectedDestination G) : Kernel.Proofs.Checked.selectedBootConsolePolicy :=
  rule.policy selectedImage

theorem Rule.ofRun (run : InductiveRun I)
    (init : ∀ {w e b}, Booted pin w e b → ∀ sig, G w e sig b 0 b)
    (step : ∀ {w e sig b k a c o}, Booted pin w e b →
      Live.AtTrace e sig b k a c o → Edge e sig k a c o →
      I w e sig b k a → Intact w b a → G w e sig b k a →
      Approved d w e (traceWith e sig b) (obsWith e sig b) k →
      G w e sig b (k+1) c ∧ Checked d w e (traceWith e sig b) (obsWith e sig b) k) :
    Rule pin d G := by
  refine ⟨init,?_⟩
  intro w e sig b k hb cov g pre
  have safe := run.safe.boundary hb sig
  have prev := cov.mono (Nat.le_succ k)
  have edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k) := next_actual (next_of_coverage safe k cov)
  have en := entry hb
  have tr := Live.AtTrace.ofSpan (exact_span safe prev) edge
    (b₀ := b) rfl covered_zero en.step en.ticks
  obtain ⟨inv,intact,_⟩ := run.atBoundary hb prev
  obtain ⟨next,ok⟩ := step hb tr edge inv intact g pre
  exact ⟨next,fun _ => ok⟩
end Kernel.Proofs.Direct.Console
