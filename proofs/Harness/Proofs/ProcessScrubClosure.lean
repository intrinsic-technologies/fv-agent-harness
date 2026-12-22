import Harness.Proofs.ProcessScrubAssembly
import Harness.Proofs.ProcessScrubTail
import Harness.Proofs.ProcessScrubFaultSite

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessScrub
open Harness.Spec.Headline
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

theorem Observed.suspended (trace : Observed) (kernel : JobChannel.HTTPS.Agent.Kernel)
    (views : ServiceTrace.ViewAtTlsCut) (forms : ServiceForms) : SuspendedBytes := by
  intro r ed pinned k t first kt cov lib i ki it start left away allowed x region clean
  apply Classical.byContradiction
  intro diff
  obtain ⟨missed,fault,changed⟩ := trace.issued.changed kernel r ed pinned k t first kt cov lib
    i ki it start left away allowed x region clean diff
  have frame := trace.faultFrame kernel views forms r ed pinned k t first kt cov lib
    i ki it start left missed fault
  exact changed (frame x region)

theorem scrubAtObservedCuts (startup : PageOnce → Launches) (trace : Observed)
    (kernel : JobChannel.HTTPS.Agent.Kernel) (views : ServiceTrace.ViewAtTlsCut)
    (forms : ServiceForms) : Headline.ScrubAtCuts :=
  scrubFromTrace startup (trace.suspended kernel views forms) trace

end Harness.Proofs.ProcessScrub
