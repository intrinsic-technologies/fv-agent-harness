import Kernel.Spec.Guarantees.Configured
import Kernel.Spec.CoveredRun.Run

namespace Kernel.Proofs.CoveredRun
open Kernel.Spec.CoveredRun Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

theorem writesConfined {d : Destination} (conf : ConfinementGuarantee (configured d) d)
    {r : Run (configured d)} {t : Nat} (cov : r.Covered t) :
    WritesConfined r t := by
  intro j lt b c
  have step := cov.mono (show j + 1 ≤ t from lt)
  refine ⟨conf.device.writes _ _ _ _ r.boot j step, ?_⟩
  intro user i active
  obtain ⟨reg, _, stores, ctrl⟩ :=
    conf.confinement.ring3Step _ _ _ _ r.boot j i step user active
  refine ⟨reg, stores, ?_⟩
  rcases ctrl with ⟨uc, mem⟩ | ⟨kc, gate, mem⟩
  · exact .inl ⟨uc, fun p hp => mem p (fun h => hp (.inl h)) (fun h => hp (.inr h))⟩
  · exact .inr ⟨kc, gate, fun p hp => mem p (fun h => hp (.inl h))
      (fun h => hp (.inr (.inr (.inl h)))) (fun h => hp (.inr (.inr (.inr h))))
      (fun h => hp (.inr (.inl h)))⟩

end Kernel.Proofs.CoveredRun
