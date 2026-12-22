import Kernel.Spec.Guarantees.Configured
import Kernel.Spec.CoveredRun.Run

set_option autoImplicit false

namespace Kernel.Proofs.CoveredRun
open Kernel.Spec.CoveredRun Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

theorem rejectedFramesIsolated {d : Destination} (ingress : IngressGuarantee (configured d))
    {r : Run (configured d)} {t : Nat} (cov : r.Covered t) :
    RejectedFramesIsolated r t := by
  intro rx same other
  obtain ⟨matched, agree⟩ :=
    ingress.isolation r.world r.env r.signals rx t r.initial r.boot same cov
  refine ⟨matched, ?_⟩
  intro j le
  obtain ⟨slots, cpl, _, _, _, _, cpu, _, accepted, outputs⟩ := agree j le
  exact ⟨slots, cpl, fun user => cpu (.inl user), accepted, outputs⟩

end Kernel.Proofs.CoveredRun
