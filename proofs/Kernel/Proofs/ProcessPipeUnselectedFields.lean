import Kernel.Proofs.ProcessPipeCall
import Kernel.Proofs.ProcessSwitchRetry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open Kernel.Proofs.KernelObjects.Ramfs (ofKind ofObj)
open ProcessSwitch (SavedIssue)
open RunGuardCold (ParkHandler)
open SlotModel.Schedule (roundSlot)
set_option autoImplicit false

def RetryFields : Prop :=
  ∀ {w e sig b u ret idle first n flag d x t a j ip},
    ParkHandler w e sig b u ret idle first n flag d x t a →
    let i := roundSlot first n
    let s := traceWith e sig b
    j < d → Away s i j t → nr s j < 4 →
    SavedIssue w e sig b j i ip (regRax (s j).cpu) 2 x →
    a.cpu.GPR[6] = (s j).cpu.GPR[7] ∧
    (∀ f, slotNumber a.cpu.external i f = slotNumber (s j).cpu.external i f) ∧
    ∀ (f : Fin 32) (o : Fin 128), slotNumber a.cpu.external i f = o.val + 1 →
      ofKind a.cpu.external o.val = ofKind (s j).cpu.external o.val ∧
      ofObj a.cpu.external o.val = ofObj (s j).cpu.external o.val

end Kernel.Proofs.Direct.ProcessPipeCall
