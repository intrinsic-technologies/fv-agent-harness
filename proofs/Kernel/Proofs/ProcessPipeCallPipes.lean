import Kernel.Proofs.ProcessPipeCallEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open Kernel.Spec Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView
set_option autoImplicit false

def Pipes : Prop :=
  ∀ {w e sig b k n}, Booted pin w e b → FirstUser (traceWith e sig b) k →
    CoveredPrefix e sig b (k+n) →
    let s := traceWith e sig b
    ∃ f, PipeHistory f pin s k (k+n) ∧
      ∀ i j l p wr, k ≤ j → l ≤ k+n → Call pin s i j → Next s i j l →
        nr s j = scalar wr → Endpoint s i j p wr → PipeResult f pin s k i j l p wr

end Kernel.Proofs.Direct.ProcessPipeCall
