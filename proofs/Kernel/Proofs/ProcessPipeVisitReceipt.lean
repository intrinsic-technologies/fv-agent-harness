import Kernel.Proofs.ProcessPipeVisitSchedule
import Kernel.Proofs.ProcessPipeCallAttribution

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVisit
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Execution ProcessPipeCall
set_option autoImplicit false

def TransferReceipt : Prop :=
  ∀ {w e sig b k t p wr xs i j l}, Booted pin w e b →
    let s := traceWith e sig b
    FirstUser s k → CoveredPrefix e sig b l → t < l → Commit s k t p wr xs →
    Issuer pin s k t p wr xs i j → nr s j = scalar wr → Next s i j l →
    PipeResult (who s k) pin s k i j l p wr

end Kernel.Proofs.Direct.ProcessPipeVisit
