import Kernel.Proofs.PipeRetryHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView
open RunGuardCold ProcessSwitch
open SlotModel.Schedule (roundSlot)
set_option autoImplicit false

def BlockedLive : Prop :=
  ∀ {w e sig b u ret idle first n flag d x t a j ip},
    ParkHandler w e sig b u ret idle first n flag d x t a →
    let i := roundSlot first n
    let s := traceWith e sig b
    j < d → SavedIssue w e sig b j i ip (regRax (s j).cpu) 2 x →
    ∀ r, j ≤ r → r ≤ t → Transport.live link (s r) i

end Kernel.Proofs.Direct.PipeRetry
