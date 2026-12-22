import Kernel.Proofs.World
import Kernel.Spec.Guarantees.ProcessView.Calls

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ClockCall
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
set_option autoImplicit false

def History : Prop :=
  ∀ w e sig b, Booted pin w e b → ∀ k n, FirstUser (traceWith e sig b) k →
    CoveredPrefix e sig b (k+n) →
    let s := traceWith e sig b
    ∀ i j l, k ≤ j → l ≤ k+n → Call pin s i j → Next s i j l → nr s j = 32 →
      ClockResult e s i k j l

end Kernel.Proofs.Direct.ClockCall
