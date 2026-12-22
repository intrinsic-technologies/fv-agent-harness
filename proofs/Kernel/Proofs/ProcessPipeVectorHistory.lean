import Kernel.Proofs.ProcessPipeVectorReached
import Kernel.Proofs.BlockedOriginAdvanceSpec

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVector
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false

def HistoryWith (H : EntryHistory) : Prop :=
  ∀ {w e sig b k u ret idle first n flag d x r a} {write : Bool},
    ParkHandler w e sig b u ret idle first n flag d x r a →
    H w e sig b d x →
    let i := roundSlot first n
    let s := traceWith e sig b
    FirstUser s k → procWord i x.cpu.external 14 = (if write then 3 else 2) →
    ∃ j m, k ≤ j ∧ j < d ∧ nr s j = scalar write + 2 ∧ 0 < m ∧
      Resume.PlanCost e sig (Issued s k j i write) m r a
        (fun l c => ParkReturn w e sig b u ret idle flag (if write then 3 else 2) r a m l c ∧
          PipeRetry.BodyHistory e sig b i (if write then 3 else 2) r a l c)

end Kernel.Proofs.Direct.ProcessPipeVector
