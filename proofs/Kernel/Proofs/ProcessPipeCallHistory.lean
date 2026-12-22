import Kernel.Proofs.ProcessPipeCallInterface

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open Kernel.Spec Kernel.Spec.Execution Kernel.Spec.Guarantees
set_option autoImplicit false

def Receipts : Prop :=
  ∀ {w e sig b k n}, Booted pin w e b → FirstUser (traceWith e sig b) k →
    CoveredPrefix e sig b (k+n) →
    ProcessView.Rings.Journal (traceWith e sig b) k n ∧ ScalarAttempts w e sig b k n

theorem Receipts.journal (h : Receipts) {w e sig b k n}
    (boot : Booted pin w e b) (first : FirstUser (traceWith e sig b) k)
    (cov : CoveredPrefix e sig b (k+n)) : ProcessView.Rings.Journal (traceWith e sig b) k n :=
  (h boot first cov).1

theorem Receipts.attempts (h : Receipts) {w e sig b k n}
    (boot : Booted pin w e b) (first : FirstUser (traceWith e sig b) k)
    (cov : CoveredPrefix e sig b (k+n)) : ScalarAttempts w e sig b k n :=
  (h boot first cov).2

end Kernel.Proofs.Direct.ProcessPipeCall
