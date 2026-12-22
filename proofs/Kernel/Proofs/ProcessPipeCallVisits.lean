import Kernel.Proofs.ProcessPipeCallClose
import Kernel.Proofs.ProcessPipeCallFresh
import Kernel.Proofs.ProcessPipeVisitProject

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open Kernel.Spec Kernel.Spec.Guarantees
open ProcessPipeVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem pipesOfVisits (both : VisitThrough) (retry : PipeRetry.ScalarRetry)
    (answer : ∀ {w e sig b}, Booted pin w e b → ProcessSwitch.AnswerReturns w e sig b) :
    Pipes :=
  pipes receipts (VisitThrough.attribution both) (VisitThrough.receipt both)
    (StrongFreshScalar.forget physicalFreshScalar) retry answer

end Kernel.Proofs.Direct.ProcessPipeCall
