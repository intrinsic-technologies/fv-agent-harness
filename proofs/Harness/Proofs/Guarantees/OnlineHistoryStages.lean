import Harness.Proofs.Guarantees.OnlineHistory
import Harness.Proofs.Guarantees.OnlineHistoryJournalSpec
import Harness.Proofs.Guarantees.AuthorizeRunSpec
import Harness.Proofs.Guarantees.AuthorizeBootSpec
import Harness.Proofs.Guarantees.HttpRoutePhysical

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 550000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ServiceObservable.OnlineHistory

theorem stages (runs : RunsAtCuts) (boot : PhysicalBoot) (head : PhysicalHeader)
    (post : PhysicalPost) (reply : PhysicalReply) : Stages := by
  intro r ed pinned k n first cov lib key enabled
  have run := runs pinned first cov lib
  exact ⟨HttpRoute.Ready r k n, boot run enabled, head run enabled,
    post run enabled, reply run enabled⟩

theorem keyed (runs : RunsAtCuts) (boot : PhysicalBoot) (head : PhysicalHeader)
    (post : PhysicalPost) (reply : PhysicalReply) : KeyedPath :=
  keyedPath (stages runs boot head post reply)

end Harness.Proofs.ServiceObservable.OnlineHistory
