import Kernel.Proofs.ProcessSwitchImage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (stateWord)
set_option autoImplicit false

def ChoiceVisits : Prop :=
  ∀ {w e sig b m x i l},
    Booted pin w e b → CoveredPrefix e sig b l →
    Approach w e sig b m x → stateWord x.cpu.external i = 1 → m ≤ l →
    ProcessView.User (traceWith e sig b) l i →
    ProcessView.Away (traceWith e sig b) i m l →
    (∀ t, m ≤ t → t ≤ l → Transport.live ProcessRun.lm (traceWith e sig b t) i) →
    ∃ u ret t a, m ≤ t ∧ t ≤ l ∧ ParkFacts w e sig b u ret false t a ∧
      ParkChoice i ret (view a) ∧
      Frame (IssueBytes i) x.cpu.external a.cpu.external ∧
      Frame (UserState.Reads i) x.cpu.external a.cpu.external

end Kernel.Proofs.Direct.ProcessSwitch
