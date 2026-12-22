import Kernel.Proofs.ProcessPipeVisitSchedule
import Kernel.Proofs.ProcessSwitchRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVisit
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Proofs.Checked.Execution
open SlotModel.Schedule (stateWord RoundEntry)
open RunGuardCold
set_option autoImplicit false

def RestartByUserPreserves (R : TraceStates → Nat → Nat → Prop) : Prop :=
  ∀ {w e sig b u ret l x i t}, ParkFacts w e sig b u ret false l x →
    ParkChoice i ret (view x) → stateWord x.cpu.external i = 1 →
    l ≤ t → (∀ r, l ≤ r → r < t → (traceWith e sig b r).cpu.CPL ≠ 3) →
    CoveredPrefix e sig b t → (traceWith e sig b t).cpu.CPL = 3 →
    (∃ d y, l < d ∧ d < t ∧ WaitingScan w e sig b d y none 0x2071d0 ∧
      RoundEntry 0x2071d0 (view y) ∧
      (∀ v, stateWord y.cpu.external v = 2 →
        Frame (ProcessSwitch.IssueBytes v) x.cpu.external y.cpu.external) ∧
      R (traceWith e sig b) l d) ∨
    (R (traceWith e sig b) l t ∧
      ∀ v, stateWord (traceWith e sig b t).cpu.external v = 2 →
        Frame (ProcessSwitch.IssueBytes v) x.cpu.external (traceWith e sig b t).cpu.external)

end Kernel.Proofs.Direct.ProcessPipeVisit
