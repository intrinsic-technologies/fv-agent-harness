import Kernel.Proofs.ProcessFilePoolReleaseSpec

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool

open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false

def Releases (n : Nat) : Prop := n = 5 ∨ n = 28

def DescriptorRow (accept : Nat → Prop) : Prop :=
  ∀ {w e sig b j i n ip t}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip →
    let s := traceWith e sig b
    accept (ProcessView.nr s j) → i ≠ 1 → j < t → (s t).cpu.CPL = 3 →
    ∃ m d, j < m ∧ m ≤ t ∧ s m = d ∧
      Assembly.Slice.AnswerStop w e sig b j i m d ∧ Descriptions s (j+1) m

def GenerationRow : Prop :=
  ∀ {w e sig b j i n ip t}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip →
    let s := traceWith e sig b
    Releases (ProcessView.nr s j) → j < t → (s t).cpu.CPL = 3 →
    ∃ m d, j < m ∧ m ≤ t ∧ s m = d ∧
      Assembly.Slice.AnswerStop w e sig b j i m d ∧ Generations s (j+1) m

end Kernel.Proofs.Direct.ProcessFilePool
