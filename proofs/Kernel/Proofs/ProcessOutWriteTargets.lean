import Kernel.Proofs.ProcessOutWrite

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelObjects.FdPipe
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false

def WriteTargets (m : Ram) (i : Fin 16) : Prop :=
  ∀ (d : Fin 32) (k : Fin 128), slotNumber m i d = k.val + 1 →
    ofKind m k.val = 1 → 4 ≤ (ofObj m k.val).toNat

def WriteTargetsAtEntry : Prop :=
  ∀ {w e sig b j i}, PhysicalEntry LiveQueueVisits w e sig b j i →
    WriteTargets (traceWith e sig b j).cpu.external i

end Kernel.Proofs.Direct.ProcessOutside
