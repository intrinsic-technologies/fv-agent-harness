import Kernel.Proofs.ProcessPipeVisitTrace
import Kernel.Proofs.ProcessRingsRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVisit
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold PipeRetry
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false
set_option maxRecDepth 8192

def OtherPlans : Prop :=
  ∀ {w e sig b u ret idle first n flag d x l a},
    ParkHandler w e sig b u ret idle first n flag d x l a →
    let i := roundSlot first n
    let number := procWord i x.cpu.external 14
    number = 24 ∨ number = 30 →
    ∃ m, 0 < m ∧ Resume.PlanCost e sig
      (fun v z c o => ParkTick w e sig b v z c o ∧ Frame BootRows z.cpu.external c.cpu.external)
      m l a (fun r y => ParkReturn w e sig b u ret idle flag number l a m r y ∧
        BodyHistory e sig b i number l a r y)

end Kernel.Proofs.Direct.ProcessPipeVisit
