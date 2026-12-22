import Kernel.Proofs.ProcessPipeCall
import Kernel.Proofs.ProcessSwitchRetry
import Kernel.Proofs.ProcessSwitchBoundary
import Kernel.Proofs.ProcessPipeCallPark

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open SlotModel.SysTransition (procWord)
open SlotModel.Schedule (roundSlot)
open RunGuardCold (ParkHandler ParkReturn ParkTick)
set_option autoImplicit false

def UnselectedPlan : Prop :=
  ∀ {w e sig b u ret idle first n flag d x t a k L dir},
    ParkHandler w e sig b u ret idle first n flag d x t a →
    let i := roundSlot first n
    let s := Execution.traceWith e sig b
    FirstUser s k → Execution.CoveredPrefix e sig b L → t ≤ L →
    (procWord i x.cpu.external 14).toNat = scalar dir →
    (∀ q, selected a.cpu.external i a.cpu.GPR[6] q dir → ¬ Transport.bootPipe link s t q.val) →
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (ParkTick w e sig b) m t a (fun r y =>
      ParkReturn w e sig b u ret idle flag (procWord i x.cpu.external 14) t a m r y ∧
      AttemptFrame i a y ∧ (r ≤ L → ∀ v, t ≤ v → v < r → ∀ p wr xs, ¬ Commit s k v p wr xs))

end Kernel.Proofs.Direct.ProcessPipeCall
