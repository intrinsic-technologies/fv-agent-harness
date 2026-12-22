import Kernel.Proofs.BlockFrameHistory
import Kernel.Proofs.PipeRetryHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BlockFrame
open Kernel.Spec.Execution Kernel.Spec.Guarantees
open RunGuardCold
open SlotModel.Schedule (roundSlot)
set_option autoImplicit false

def AtRetry : Prop :=
  ∀ {w e sig b u ret idle first n flag d x t a j},
    ParkHandler w e sig b u ret idle first n flag d x t a →
    let i := roundSlot first n
    let s := traceWith e sig b
    j < d → Pending s i j t → Same s i j t

end Kernel.Proofs.Direct.BlockFrame
