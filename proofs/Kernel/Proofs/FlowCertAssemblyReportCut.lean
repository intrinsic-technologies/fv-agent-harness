import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.ConsolePolicy
import Kernel.Proofs.ConsoleRunReportCheck

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions

variable {w : InitialWorld} {e : PlatformEnv} {model a b : PlatformState}
variable {sig : SignalSchedule} {i k : Nat} {up : Bool}

theorem consoleRule {I : Invariant} (run : InductiveRun I)
    (classify : ∀ {w e sig model k x y o}, Resume.Boundary I w e sig model k x →
      Edge e sig k x y o → o.uartWrites = [] ∨ Console.Report.Check Kernel.Proofs.selectedDestination w e sig model k x y o) :
    Console.Rule pin Kernel.Proofs.selectedDestination I := by
  refine Console.Rule.ofRun run run.init ?_
  intro w e sig model k x y o hb actual edge inv intact _ _
  have next := (run.atBoundary hb actual.coveredNext).1
  have cfg := (run.atBoundary hb actual.covered).2.2
  rw [← actual.state] at cfg
  rw [← actual.stateNext] at next
  refine ⟨next,?_⟩
  rcases classify ⟨hb,actual.covered,actual.state.symm,inv,intact,cfg⟩ edge with silent | report
  · exact Console.Checked.silent (actual.observed ▸ silent)
  · exact report.checked actual.observed

end Kernel.Proofs.Direct.FlowCert
