import Harness.Proofs.ProcessOrderingTurns
import Harness.Proofs.ProcessOrderingProvider
import Harness.Proofs.ProcessCoreRequestsSpec
import Harness.Proofs.ProcessOrderingConsequences

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
namespace Harness.Proofs.ProcessOrdering
open Harness.Spec.Headline

theorem ordered (controller : Headline.ControllerAtCuts) (history : ReplyHistory.Histories) :
    Orders := by
  intro r ed pin t cov server tls auth
  rcases controller r ed pin t cov with zero | ⟨frames,emits⟩
  · have empty : t - userStart r t = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_eq zero)
    change OrderedCommands r (userStart r t) (t - userStart r t) ed server
      (tlsExchanges r (userStart r t) (t - userStart r t))
    rw [empty]
    exact (Headline.commands_zero r _ ed server).1
  obtain ⟨_,series⟩ := turns (history r ed pin t cov tls) ed
  exact provider frames emits series (auth t cov)

end Harness.Proofs.ProcessOrdering
