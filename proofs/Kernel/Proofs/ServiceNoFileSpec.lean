import Kernel.Proofs.World
import Kernel.Spec.Guarantees.ProcessView.Files

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ServiceNoFile
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView
set_option autoImplicit false

def AtUser : Prop :=
  ∀ {w e sig b j}, Booted pin w e b → Execution.CoveredPrefix e sig b j →
    ∀ p : Slot, p.val < 3 → p ≠ 1 → User (Execution.traceWith e sig b) j p →
    ∀ fd o u, ¬ Files.File (Execution.traceWith e sig b j) p fd o u

end Kernel.Proofs.Direct.ServiceNoFile
