import Kernel.Proofs.PipeRetryPlan
import Kernel.Proofs.BlockedOriginHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessPipeCall
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192

def ScalarSleeping : Prop :=
  ∀ {w e sig b u ret idle first n flag d x t a k L dir},
    ParkHandler w e sig b u ret idle first n flag d x t a →
    let i := roundSlot first n
    let s := traceWith e sig b
    Sleepers w e sig b d x → FirstUser s k → CoveredPrefix e sig b L → t ≤ L →
    (procWord i x.cpu.external 14).toNat = scalar dir →
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (ParkTick w e sig b) m t a (fun r y =>
      ParkReturn w e sig b u ret idle flag (procWord i x.cpu.external 14) t a m r y ∧
      AttemptFrame i a y ∧ (r ≤ L → ∀ p wr v xs, t ≤ v → v < r → Commit s k v p wr xs →
        owner p wr = i ∧ y.cpu.GPR[0] ≠ kBlock))

end Kernel.Proofs.Direct.PipeRetry
