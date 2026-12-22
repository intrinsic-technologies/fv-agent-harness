import Harness.Proofs.Guarantees.JournalPage
import Harness.Proofs.Guarantees.HttpRouteSetup
import Harness.Proofs.ProcessTransportConnectJournal
import Harness.Proofs.ProcessTransportJournalSend
import Harness.Proofs.ProcessTransportPollJournalTail
import Harness.Proofs.ProcessTransportRecvJournalRun

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ServiceObservable.HttpRoute
open JobChannel.HTTPS.Agent (KernelRun)
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

theorem blackBoxHttp (seen : Harness.Proofs.ProcessScrub.Observed) :
    OnlineHistory.PhysicalRun := by
  have poll : ∀ {r : KernelRun} {k t : Nat} {cfg : FilterConfig},
      Horizon r k t → Simulates r k t → ViewAt r k t → Dispatches r k t →
        Poll.JournalOnlineCall r k t cfg := by
    intro r k t cfg p sim view dispatch start n d j s vs z peer link frame access route sock net
    exact (Poll.journalCalls (cfg := cfg) p sim view dispatch).2
      (d := d) (j := j) (vs := vs) link frame access route sock net
  have receive : Recv.JournalReceive := by
    intro origin env first indexTick stop config state socket remote stack input cut atCut ops live up net
    refine Recv.journalReceive journalSendSegment ?_ input cut atCut ops live up net
    intro r k t cfg p view forms start n d j s vs z peer link frame access route sock target
    exact poll (cfg := cfg) p (p.simulates view forms) view (p.dispatches view)
      (d := d) (j := j) (vs := vs) link frame access route sock target
  obtain ⟨offline,online⟩ := journalFromSegments seen receive
  intro env first ticks key run keyed m root caller cpu loop wire earlier post ready fresh
  refine runFromJournal (configureJournal journalSendSegment ?_) offline online
    (finishCloseJournal journalSendSegment poll) run keyed post ready fresh
  intro r k t cfg p sim view dispatch start n d s vs z link frame
  exact (Poll.journalCalls (cfg := cfg) p sim view dispatch).1 (d := d) (vs := vs) link frame

end Harness.Proofs.ServiceObservable.HttpRoute
