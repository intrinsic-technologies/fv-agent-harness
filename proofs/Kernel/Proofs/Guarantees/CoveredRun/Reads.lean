import Kernel.Spec.Guarantees.Configured
import Kernel.Spec.CoveredRun.Run

set_option autoImplicit false

namespace Kernel.Proofs.CoveredRun
open Kernel.Spec.CoveredRun Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

theorem hiddenReadsConfined {d : Destination} (conf : ConfinementGuarantee (configured d) d)
    {r : Run (configured d)} {t : Nat} (cov : r.Covered t) :
    HiddenReadsConfined r t := by
  intro j le b user i active hidden
  have read := conf.confinement.ring3Read.1
    r.world r.env r.signals r.initial r.boot j i
  constructor
  · intro m backing agree
    exact (read m (cov.mono le) user active backing agree).1
  · intro lt m backing agree
    exact ((read m (cov.mono le) user active backing agree).2 (cov.mono lt)).1

end Kernel.Proofs.CoveredRun
