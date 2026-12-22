import Kernel.Proofs.ProcessPipeVisitSchedule
import Kernel.Proofs.ProcessSwitchRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVisit
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Checked.Execution
open SlotModel.Schedule (stateWord RoundEntry)
open RunGuardCold
set_option autoImplicit false

def Restart.Frames (x y : PlatformState) : Prop :=
  ∀ v, Transport.live ProcessRun.lm y v →
    Frame (ProcessSwitch.IssueBytes v) x.cpu.external y.cpu.external ∧
    Frame (UserState.Reads v) x.cpu.external y.cpu.external

def RestartWithFrames : Prop :=
  ∀ {w e sig b u ret l x i k t p wr xs}, ParkFacts w e sig b u ret false l x →
    ParkChoice i ret (view x) → stateWord x.cpu.external i = 1 →
    Inside e sig b l t →
    FirstUser (Execution.traceWith e sig b) k → Execution.CoveredPrefix e sig b (t+1) →
    Commit (Execution.traceWith e sig b) k t p wr xs →
    ∃ d y, l < d ∧ d ≤ t ∧ WaitingScan w e sig b d y none 0x2071d0 ∧
      RoundEntry 0x2071d0 (view y) ∧ Restart.Frames x y ∧
      ∀ r, l ≤ r → r < d → ∀ a q write data, FirstUser (Execution.traceWith e sig b) a →
        ¬ Commit (Execution.traceWith e sig b) a r q write data

end Kernel.Proofs.Direct.ProcessPipeVisit
