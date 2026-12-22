import Kernel.Proofs.World
import Kernel.Spec.Guarantees.ProcessView.Files

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FileHistory

open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView

set_option autoImplicit false

def AtCuts : Prop :=
  ∀ w e sig b, Booted pin w e b → ∀ k n, FirstUser (traceWith e sig b) k →
    CoveredPrefix e sig b (k+n) → Files.History pin (traceWith e sig b) k (k+n)

end Kernel.Proofs.Direct.FileHistory
