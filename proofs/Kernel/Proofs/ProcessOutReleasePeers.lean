import Kernel.Proofs.ProcessOutReleaseLive
import Kernel.Proofs.ProcessSwitchRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Release
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false

def PeerRow : Prop :=
  ∀ {w e sig b j i n ip t}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip →
    let s := traceWith e sig b
    ((regRax (s j).cpu).toNat = 5 ∨ (regRax (s j).cpu).toNat = 28) →
    j < t → (s t).cpu.CPL = 3 →
    ∃ m d, j < m ∧ m ≤ t ∧ s m = d ∧
      Assembly.Slice.AnswerStop w e sig b j i m d ∧ Along s (j+1) m ∧
      ∀ v, v ≠ i → Frame (ProcessSwitch.IssueBytes v) (s j).cpu.external d.cpu.external

end Kernel.Proofs.Direct.ProcessOutside.Release
