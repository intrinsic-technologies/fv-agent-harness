import Kernel.Spec.Guarantees.Configured
import Kernel.Spec.CoveredRun.Run

set_option autoImplicit false

namespace Kernel.Proofs.CoveredRun

open Kernel.Spec.CoveredRun Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

theorem framesFromService {d : Destination} (all : ConfiguredGuarantees d)
    {r : Run (configured d)} {t : Nat} (cov : r.Covered t) :
    FramesFromService r t := by
  have transport :=
    ((all.2.1.transport r.signals).2 r.world r.env r.initial r.boot).2.2
  refine ⟨(transport t cov).2.2.2.1, ?_⟩
  intro j lt
  have step := cov.mono (show j + 1 ≤ t from lt)
  have post := (transport j (cov.mono (Nat.le_of_lt lt))).2.2.2.2.2.2.2 step
  have egress :=
    all.1.egress.networkEgress r.world r.env r.signals r.initial r.boot j step
  refine ⟨egress.1, ?_⟩
  intro e hit
  obtain ⟨trigger, _, _, _, _, _, allowed, c, send, size, first, _, bytes⟩ :=
    post.2.2.2.1 e hit
  exact ⟨trigger, allowed, c, send, size, first, bytes⟩

end Kernel.Proofs.CoveredRun
