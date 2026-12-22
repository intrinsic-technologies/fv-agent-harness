import Kernel.Proofs.ProcessPipeCallPark
import Kernel.Proofs.ProcessSwitchAdvance
import Kernel.Proofs.ProcessSwitchQuiet

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open RunGuardCold ProcessPipeCall
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false
set_option maxRecDepth 8192

def ScalarRetryPlan : Prop :=
  ∀ {w e sig b u ret idle first n flag k x t a},
    ParkHandler w e sig b u ret idle first n flag k x t a →
    (procWord (roundSlot first n) x.cpu.external 14 = 0 ∨
      procWord (roundSlot first n) x.cpu.external 14 = 1) →
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (ParkTick w e sig b) m t a (fun r y =>
      ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
        t a m r y ∧ AttemptFrame (roundSlot first n) a y)

end Kernel.Proofs.Direct.PipeRetry
