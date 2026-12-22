import Kernel.Proofs.ProcessPipeVisitReceipt

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVisit
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Execution ProcessPipeCall
set_option autoImplicit false

def AttributedThrough (s : TraceStates) (k t : Nat) (p : Rings.Pipe) (wr : Bool)
    (xs : List UInt8) (l : Nat) : Prop :=
  ∃ i j, Issuer pin s k t p wr xs i j ∧
    (nr s j = scalar wr →
      (∀ r, j < r → r < t → ∀ ys, ¬ Commit s k r p wr ys) ∧
      (Next s i j l → PipeResult (who s k) pin s k i j l p wr))

def VisitThrough : Prop :=
  ∀ {w e sig b k t p wr xs l}, Booted pin w e b →
    let s := traceWith e sig b
    FirstUser s k → CoveredPrefix e sig b l → t < l → Commit s k t p wr xs →
    AttributedThrough s k t p wr xs l

end Kernel.Proofs.Direct.ProcessPipeVisit
